/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082F03U : Rat := ((29635946171422412084589 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082F03LogArgument : Rat := ((879102942285937308180399937286644824491298921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082F03AtanArgument : Rat := ((9878648723807470694863 : Rat) / 300672729150000000000)
theorem q11EdgeS002G022082F03U_exact : q11EdgeS002G022082X + frequencyEdge 3 = q11EdgeS002G022082F03U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 2 + (7 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (29635946171422412084589 : Int) * 5031030560458060805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G022082X + frequencyEdge 3) = N3.frac (29635946171422412084589) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082F03U = N3.frac (29635946171422412084589) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29635946171422412084589 : Int) * 5031030560458060805000 = (29635946171422412084589 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X + frequencyEdge 3) = q11EdgeS002G022082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082F03LogArgument_exact : q11EdgeS002G022082F03U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082F03LogArgument := by
  have hBridge1 : q11EdgeS002G022082F03U = N3.frac (29635946171422412084589) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29635946171422412084589 : Int) * (29635946171422412084589 : Int) * (25311268500262949416796221301077248025000000 : Int) = (878289305475446724842897437286644824491298921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082F03U * q11EdgeS002G022082F03U) = N3.frac (878289305475446724842897437286644824491298921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03U ^ 2) = (q11EdgeS002G022082F03U * q11EdgeS002G022082F03U) := pow_two q11EdgeS002G022082F03U
  have hBridge8 : (q11EdgeS002G022082F03U ^ 2) = N3.frac (878289305475446724842897437286644824491298921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((878289305475446724842897437286644824491298921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (879102942285937308180399937286644824491298921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082F03U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (879102942285937308180399937286644824491298921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082F03LogArgument = N3.frac (879102942285937308180399937286644824491298921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (879102942285937308180399937286644824491298921 : Int) * 25311268500262949416796221301077248025000000 = (879102942285937308180399937286644824491298921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082F03U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082F03AtanArgument_exact : q11EdgeS002G022082F03U / q11EdgeS002G022082Y = q11EdgeS002G022082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G022082F03U = N3.frac (29635946171422412084589) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29635946171422412084589 : Int) * 1006206112091612161 * (300672729150000000000 : Int) = (9878648723807470694863 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082F03U / q11EdgeS002G022082Y) = N3.frac (9878648723807470694863) (300672729150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082F03AtanArgument = N3.frac (9878648723807470694863) (300672729150000000000) := rfl
  have hInt10 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9878648723807470694863 : Int) * 300672729150000000000 = (9878648723807470694863 : Int) * 300672729150000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082F03U / q11EdgeS002G022082Y) = q11EdgeS002G022082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082F03LogK : Int := 5
def q11EdgeS002G022082F03LogDown : Rat := ((596685762611 : Rat) / 549755813888)
def q11EdgeS002G022082F03LogUp : Rat := ((1193371525223 : Rat) / 1099511627776)
def q11EdgeS002G022082F03LogY : Rat := ((46929948723 : Rat) / 1146441576499)
theorem q11EdgeS002G022082F03LogK_exact : logRed q11EdgeS002G022082F03LogArgument = q11EdgeS002G022082F03LogK := by
  have hBridge1 : q11EdgeS002G022082F03LogArgument = N3.frac (879102942285937308180399937286644824491298921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2461553502617752750050532473170360481339481 : Int) * 879102942285937308180399937286644824491298921 + (-85493894813017394078761742208083140310642546 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082F03LogArgument.num = (879102942285937308180399937286644824491298921 : Int) ∧ q11EdgeS002G022082F03LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (2461553502617752750050532473170360481339481) (-85493894813017394078761742208083140310642546) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 879102942285937308180399937286644824491298921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (879102942285937308180399937286644824491298921 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 879102942285937308180399937286644824491298921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (809960592008414381337479081634471936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (879102942285937308180399937286644824491298921 : Int) * 1 * (809960592008414381337479081634471936800000000 : Int) = (879102942285937308180399937286644824491298921 : Int) * 25311268500262949416796221301077248025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082F03LogArgument / pow2z (5 : Int)) = N3.frac (879102942285937308180399937286644824491298921) (809960592008414381337479081634471936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (809960592008414381337479081634471936800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809960592008414381337479081634471936799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (879102942285937308180399937286644824491298921 : Int) * 3 ≤ (4 : Int) * 809960592008414381337479081634471936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602533541175845600808716514677953273726103237 rfl
  have hBridge42 : (q11EdgeS002G022082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (809960592008414381337479081634471936800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809960592008414381337479081634471936799999999 rfl
  have hInt45 : (2 : Int) * 809960592008414381337479081634471936800000000 ≤ (879102942285937308180399937286644824491298921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017387642840983161866241648590990599873896763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G022082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 879102942285937308180399937286644824491298921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G022082F03LogDown_exact : rdn (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK) = q11EdgeS002G022082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogArgument = N3.frac (879102942285937308180399937286644824491298921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809960592008414381337479081634471936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879102942285937308180399937286644824491298921 : Int) * 1 * (809960592008414381337479081634471936800000000 : Int) = (879102942285937308180399937286644824491298921 : Int) * 25311268500262949416796221301077248025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK) = N3.frac (879102942285937308180399937286644824491298921) (809960592008414381337479081634471936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809960592008414381337479081634471936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193371525222 : Int) * 809960592008414381337479081634471936800000000 ≤ (879102942285937308180399937286644824491298921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 686377636812351742077543770421517807702429696 rfl
  have hInt18 : (879102942285937308180399937286644824491298921 : Int) * 1099511627776 < ((1193371525222 : Int)+1) * 809960592008414381337479081634471936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123582955196062639259935311212954129097570303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK)) = N3.frac (1193371525222) 1099511627776 := root129_rdn_cert (1193371525222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F03LogDown = N3.frac (596685762611) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193371525222 : Int) * 549755813888 = (596685762611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK)) = q11EdgeS002G022082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F03LogUp_exact : rup (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK) = q11EdgeS002G022082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogArgument = N3.frac (879102942285937308180399937286644824491298921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809960592008414381337479081634471936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879102942285937308180399937286644824491298921 : Int) * 1 * (809960592008414381337479081634471936800000000 : Int) = (879102942285937308180399937286644824491298921 : Int) * 25311268500262949416796221301077248025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK) = N3.frac (879102942285937308180399937286644824491298921) (809960592008414381337479081634471936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809960592008414381337479081634471936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193371525223 : Int)-1) * 809960592008414381337479081634471936800000000 < (879102942285937308180399937286644824491298921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686377636812351742077543770421517807702429695 rfl
  have hInt18 : (879102942285937308180399937286644824491298921 : Int) * 1099511627776 ≤ (1193371525223 : Int) * 809960592008414381337479081634471936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123582955196062639259935311212954129097570304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK)) = N3.frac (1193371525223) 1099511627776 := root129_rup_cert (1193371525223 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F03LogUp = N3.frac (1193371525223) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193371525223 : Int) * 1099511627776 = (1193371525223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082F03LogArgument / pow2z q11EdgeS002G022082F03LogK)) = q11EdgeS002G022082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F03LogY_exact : logCoordinate q11EdgeS002G022082F03LogDown = q11EdgeS002G022082F03LogY := by
  have hBridge1 : q11EdgeS002G022082F03LogDown = N3.frac (596685762611) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((596685762611 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (46929948723 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082F03LogDown - (1 : Rat)) = N3.frac (46929948723) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((596685762611 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1146441576499 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082F03LogDown + (1 : Rat)) = N3.frac (1146441576499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46929948723 : Int) * 549755813888 * (1146441576499 : Int) = (46929948723 : Int) * 549755813888 * (1146441576499 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082F03LogDown - (1 : Rat)) / (q11EdgeS002G022082F03LogDown + (1 : Rat))) = N3.frac (46929948723) (1146441576499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082F03LogDown = ((q11EdgeS002G022082F03LogDown - (1 : Rat)) / (q11EdgeS002G022082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082F03LogDown = N3.frac (46929948723) (1146441576499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt23 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46929948723 : Int) * 1146441576499 = (46929948723 : Int) * 1146441576499 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082F03LogDown = q11EdgeS002G022082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082F03LogH0 : Rat := ((215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996 : Rat) / 215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055)
def q11EdgeS002G022082F03LogH1 : Rat := ((164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687 : Rat) / 492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165)
def q11EdgeS002G022082F03LogH2 : Rat := ((25004860582463506643815918493736917043574392563220441474769408088205304736 : Rat) / 124874641804355405222285518364508860540961359613503961732052070814886005055)
def q11EdgeS002G022082F03LogH3 : Rat := ((19026847091531821692407743835151713675317979319335 : Rat) / 133014331410935700615719585761097556388566733938077)
def q11EdgeS002G022082F03LogH4 : Rat := ((14477432952364927844043572 : Rat) / 130118500544225734440603099)
def q11EdgeS002G022082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F03LogP1 : Rat := ((2202420087143409330729 : Rat) / 1314328288325512469097001)
def q11EdgeS002G022082F03LogP2 : Rat := ((4850654240252782750342118142986139703671441 : Rat) / 1727458849492671436567786828066202031020347194001)
def q11EdgeS002G022082F03LogP3 : Rat := ((10683178334520081765193024666246211304620099927062182737921010489 : Rat) / 2270448032806461913132463970263797464381115629336435667855492196634291001)
def q11EdgeS002G022082F03LogP4 : Rat := ((23528846558482301039555612760583815259827341743236468636202979461922441466094879016481 : Rat) / 2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001)
def q11EdgeS002G022082F03LogP5 : Rat := ((51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649 : Rat) / 3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001)
def q11EdgeS002G022082F03LogP6 : Rat := ((114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121 : Rat) / 5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001)
theorem q11EdgeS002G022082F03LogH6_exact : hsum (q11EdgeS002G022082F03LogY ^ 2) 6 0 = q11EdgeS002G022082F03LogH6 := by
  have hBridge1 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt2 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge6 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge8 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082F03LogH5_exact : hsum (q11EdgeS002G022082F03LogY ^ 2) 5 1 = q11EdgeS002G022082F03LogH5 := by
  have hBridge1 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt2 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge6 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge8 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2202420087143409330729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1314328288325512469097001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH6)) = q11EdgeS002G022082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 5 0 q11EdgeS002G022082F03LogH6 q11EdgeS002G022082F03LogH5 q11EdgeS002G022082F03LogH6_exact hBridge32
theorem q11EdgeS002G022082F03LogH4_exact : hsum (q11EdgeS002G022082F03LogY ^ 2) 4 2 = q11EdgeS002G022082F03LogH4 := by
  have hBridge1 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt2 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge6 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge8 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogH4 = N3.frac (14477432952364927844043572) (130118500544225734440603099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14457611171580637160067011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2202420087143409330729 : Int) * (1 : Int) * (14457611171580637160067011 : Int) = (2202420087143409330729 : Int) * 1314328288325512469097001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH5) = N3.frac (2202420087143409330729) (14457611171580637160067011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14457611171580637160067011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130118500544225734440603099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14457611171580637160067011 + (2202420087143409330729 : Int) * 9) * (130118500544225734440603099 : Int) = (14477432952364927844043572 : Int) * 9 * 14457611171580637160067011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH5)) = N3.frac (14477432952364927844043572) (130118500544225734440603099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130118500544225734440603099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130118500544225734440603099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14477432952364927844043572 : Int) * 130118500544225734440603099 = (14477432952364927844043572 : Int) * 130118500544225734440603099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH5)) = q11EdgeS002G022082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 4 1 q11EdgeS002G022082F03LogH5 q11EdgeS002G022082F03LogH4 q11EdgeS002G022082F03LogH5_exact hBridge32
theorem q11EdgeS002G022082F03LogH3_exact : hsum (q11EdgeS002G022082F03LogY ^ 2) 3 3 = q11EdgeS002G022082F03LogH3 := by
  have hBridge1 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt2 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge6 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge8 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogH3 = N3.frac (19026847091531821692407743835151713675317979319335) (133014331410935700615719585761097556388566733938077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F03LogH4 = N3.frac (14477432952364927844043572) (130118500544225734440603099) := rfl
  have hInt19 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130118500544225734440603099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19002047344419385802245655108728222341223819134011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2202420087143409330729 : Int) * (14477432952364927844043572 : Int) * (19002047344419385802245655108728222341223819134011 : Int) = (3542821016062270023155532346213047727737169332 : Int) * 1314328288325512469097001 * 130118500544225734440603099 := rfl
  have hBridge23 : ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH4) = N3.frac (3542821016062270023155532346213047727737169332) (19002047344419385802245655108728222341223819134011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19002047344419385802245655108728222341223819134011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133014331410935700615719585761097556388566733938077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19002047344419385802245655108728222341223819134011 + (3542821016062270023155532346213047727737169332 : Int) * 7) * (133014331410935700615719585761097556388566733938077 : Int) = (19026847091531821692407743835151713675317979319335 : Int) * 7 * 19002047344419385802245655108728222341223819134011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH4)) = N3.frac (19026847091531821692407743835151713675317979319335) (133014331410935700615719585761097556388566733938077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133014331410935700615719585761097556388566733938077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133014331410935700615719585761097556388566733938077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19026847091531821692407743835151713675317979319335 : Int) * 133014331410935700615719585761097556388566733938077 = (19026847091531821692407743835151713675317979319335 : Int) * 133014331410935700615719585761097556388566733938077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH4)) = q11EdgeS002G022082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 3 2 q11EdgeS002G022082F03LogH4 q11EdgeS002G022082F03LogH3 q11EdgeS002G022082F03LogH4_exact hBridge32
theorem q11EdgeS002G022082F03LogH2_exact : hsum (q11EdgeS002G022082F03LogY ^ 2) 2 4 = q11EdgeS002G022082F03LogH2 := by
  have hBridge1 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt2 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge6 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge8 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogH2 = N3.frac (25004860582463506643815918493736917043574392563220441474769408088205304736) (124874641804355405222285518364508860540961359613503961732052070814886005055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F03LogH3 = N3.frac (19026847091531821692407743835151713675317979319335) (133014331410935700615719585761097556388566733938077) := rfl
  have hInt19 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133014331410935700615719585761097556388566733938077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24974928360871081044457103672901772108192271922700792346410414162977201011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2202420087143409330729 : Int) * (19026847091531821692407743835151713675317979319335 : Int) * (24974928360871081044457103672901772108192271922700792346410414162977201011 : Int) = (5986444318485119871762964167028987076424128103929825671798785045620745 : Int) * 1314328288325512469097001 * 133014331410935700615719585761097556388566733938077 := rfl
  have hBridge23 : ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH3) = N3.frac (5986444318485119871762964167028987076424128103929825671798785045620745) (24974928360871081044457103672901772108192271922700792346410414162977201011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24974928360871081044457103672901772108192271922700792346410414162977201011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124874641804355405222285518364508860540961359613503961732052070814886005055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24974928360871081044457103672901772108192271922700792346410414162977201011 + (5986444318485119871762964167028987076424128103929825671798785045620745 : Int) * 5) * (124874641804355405222285518364508860540961359613503961732052070814886005055 : Int) = (25004860582463506643815918493736917043574392563220441474769408088205304736 : Int) * 5 * 24974928360871081044457103672901772108192271922700792346410414162977201011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH3)) = N3.frac (25004860582463506643815918493736917043574392563220441474769408088205304736) (124874641804355405222285518364508860540961359613503961732052070814886005055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124874641804355405222285518364508860540961359613503961732052070814886005055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124874641804355405222285518364508860540961359613503961732052070814886005055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25004860582463506643815918493736917043574392563220441474769408088205304736 : Int) * 124874641804355405222285518364508860540961359613503961732052070814886005055 = (25004860582463506643815918493736917043574392563220441474769408088205304736 : Int) * 124874641804355405222285518364508860540961359613503961732052070814886005055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH3)) = q11EdgeS002G022082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 2 3 q11EdgeS002G022082F03LogH3 q11EdgeS002G022082F03LogH2 q11EdgeS002G022082F03LogH3_exact hBridge32
theorem q11EdgeS002G022082F03LogH1_exact : hsum (q11EdgeS002G022082F03LogY ^ 2) 1 5 = q11EdgeS002G022082F03LogH1 := by
  have hBridge1 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt2 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge6 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge8 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogH1 = N3.frac (164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687) (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F03LogH2 = N3.frac (25004860582463506643815918493736917043574392563220441474769408088205304736) (124874641804355405222285518364508860540961359613503961732052070814886005055) := rfl
  have hInt19 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124874641804355405222285518364508860540961359613503961732052070814886005055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164126274217979923670692092836283422203375536388909735487227866129535171738584664220114288171340055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2202420087143409330729 : Int) * (25004860582463506643815918493736917043574392563220441474769408088205304736 : Int) * (164126274217979923670692092836283422203375536388909735487227866129535171738584664220114288171340055 : Int) = (55071207223038077297901177822817055648084121511478914680454206399352225484055634182937254032544 : Int) * 1314328288325512469097001 * 124874641804355405222285518364508860540961359613503961732052070814886005055 := rfl
  have hBridge23 : ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH2) = N3.frac (55071207223038077297901177822817055648084121511478914680454206399352225484055634182937254032544) (164126274217979923670692092836283422203375536388909735487227866129535171738584664220114288171340055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164126274217979923670692092836283422203375536388909735487227866129535171738584664220114288171340055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164126274217979923670692092836283422203375536388909735487227866129535171738584664220114288171340055 + (55071207223038077297901177822817055648084121511478914680454206399352225484055634182937254032544 : Int) * 3) * (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 : Int) = (164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687 : Int) * 3 * 164126274217979923670692092836283422203375536388909735487227866129535171738584664220114288171340055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH2)) = N3.frac (164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687) (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687 : Int) * 492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 = (164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687 : Int) * 492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH2)) = q11EdgeS002G022082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 1 4 q11EdgeS002G022082F03LogH2 q11EdgeS002G022082F03LogH1 q11EdgeS002G022082F03LogH2_exact hBridge32
theorem q11EdgeS002G022082F03LogH0_exact : hsum (q11EdgeS002G022082F03LogY ^ 2) 0 6 = q11EdgeS002G022082F03LogH0 := by
  have hBridge1 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt2 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge6 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge8 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F03LogH0 = N3.frac (215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996) (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F03LogH1 = N3.frac (164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687) (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165) := rfl
  have hInt19 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2202420087143409330729 : Int) * (164291487839649037902585796369751873370319788753444172231269228748733228415036831122663099933437687 : Int) * (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) = (120612957654906736140811672587163929357520095448004551277690349611519888255568042700981296539425879225739170713631927941 : Int) * 1314328288325512469097001 * 492378822653939771012076278508850266610126609166729206461683598388605515215753992660342864514020165 := rfl
  have hBridge23 : ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH1) = N3.frac (120612957654906736140811672587163929357520095448004551277690349611519888255568042700981296539425879225739170713631927941) (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 + (120612957654906736140811672587163929357520095448004551277690349611519888255568042700981296539425879225739170713631927941 : Int) * 1) * (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) = (215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996 : Int) * 1 * 215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH1)) = N3.frac (215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996) (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996 : Int) * 215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 = (215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996 : Int) * 215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F03LogY ^ 2) * q11EdgeS002G022082F03LogH1)) = q11EdgeS002G022082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 0 5 q11EdgeS002G022082F03LogH1 q11EdgeS002G022082F03LogH0 q11EdgeS002G022082F03LogH1_exact hBridge32
theorem q11EdgeS002G022082F03LogP0_exact : (q11EdgeS002G022082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F03LogP0 := by
  have hBridge1 : q11EdgeS002G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082F03LogP1_exact : (q11EdgeS002G022082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F03LogP1 := by
  have hBridge1 : q11EdgeS002G022082F03LogP1 = N3.frac (2202420087143409330729) (1314328288325512469097001) := rfl
  have hBridge2 : q11EdgeS002G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt4 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge8 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge10 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2202420087143409330729 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1 * 1314328288325512469097001 := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogP0 * (q11EdgeS002G022082F03LogY ^ 2)) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2202420087143409330729 : Int) * 1314328288325512469097001 = (2202420087143409330729 : Int) * 1314328288325512469097001 := rfl
  have hBridge19 : (q11EdgeS002G022082F03LogP0 * (q11EdgeS002G022082F03LogY ^ 2)) = q11EdgeS002G022082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 0 q11EdgeS002G022082F03LogP0 q11EdgeS002G022082F03LogP1 q11EdgeS002G022082F03LogP0_exact hBridge19
theorem q11EdgeS002G022082F03LogP2_exact : (q11EdgeS002G022082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F03LogP2 := by
  have hBridge1 : q11EdgeS002G022082F03LogP2 = N3.frac (4850654240252782750342118142986139703671441) (1727458849492671436567786828066202031020347194001) := rfl
  have hBridge2 : q11EdgeS002G022082F03LogP1 = N3.frac (2202420087143409330729) (1314328288325512469097001) := rfl
  have hBridge3 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt4 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge8 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge10 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge9.trans hBridge8
  have hInt11 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1727458849492671436567786828066202031020347194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2202420087143409330729 : Int) * (2202420087143409330729 : Int) * (1727458849492671436567786828066202031020347194001 : Int) = (4850654240252782750342118142986139703671441 : Int) * 1314328288325512469097001 * 1314328288325512469097001 := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogP1 * (q11EdgeS002G022082F03LogY ^ 2)) = N3.frac (4850654240252782750342118142986139703671441) (1727458849492671436567786828066202031020347194001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1727458849492671436567786828066202031020347194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1727458849492671436567786828066202031020347194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4850654240252782750342118142986139703671441 : Int) * 1727458849492671436567786828066202031020347194001 = (4850654240252782750342118142986139703671441 : Int) * 1727458849492671436567786828066202031020347194001 := rfl
  have hBridge19 : (q11EdgeS002G022082F03LogP1 * (q11EdgeS002G022082F03LogY ^ 2)) = q11EdgeS002G022082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 1 q11EdgeS002G022082F03LogP1 q11EdgeS002G022082F03LogP2 q11EdgeS002G022082F03LogP1_exact hBridge19
theorem q11EdgeS002G022082F03LogP3_exact : (q11EdgeS002G022082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F03LogP3 := by
  have hBridge1 : q11EdgeS002G022082F03LogP3 = N3.frac (10683178334520081765193024666246211304620099927062182737921010489) (2270448032806461913132463970263797464381115629336435667855492196634291001) := rfl
  have hBridge2 : q11EdgeS002G022082F03LogP2 = N3.frac (4850654240252782750342118142986139703671441) (1727458849492671436567786828066202031020347194001) := rfl
  have hBridge3 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt4 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge8 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge10 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge9.trans hBridge8
  have hInt11 : (1727458849492671436567786828066202031020347194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2270448032806461913132463970263797464381115629336435667855492196634291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4850654240252782750342118142986139703671441 : Int) * (2202420087143409330729 : Int) * (2270448032806461913132463970263797464381115629336435667855492196634291001 : Int) = (10683178334520081765193024666246211304620099927062182737921010489 : Int) * 1727458849492671436567786828066202031020347194001 * 1314328288325512469097001 := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogP2 * (q11EdgeS002G022082F03LogY ^ 2)) = N3.frac (10683178334520081765193024666246211304620099927062182737921010489) (2270448032806461913132463970263797464381115629336435667855492196634291001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2270448032806461913132463970263797464381115629336435667855492196634291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2270448032806461913132463970263797464381115629336435667855492196634291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10683178334520081765193024666246211304620099927062182737921010489 : Int) * 2270448032806461913132463970263797464381115629336435667855492196634291001 = (10683178334520081765193024666246211304620099927062182737921010489 : Int) * 2270448032806461913132463970263797464381115629336435667855492196634291001 := rfl
  have hBridge19 : (q11EdgeS002G022082F03LogP2 * (q11EdgeS002G022082F03LogY ^ 2)) = q11EdgeS002G022082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 2 q11EdgeS002G022082F03LogP2 q11EdgeS002G022082F03LogP3 q11EdgeS002G022082F03LogP2_exact hBridge19
theorem q11EdgeS002G022082F03LogP4_exact : (q11EdgeS002G022082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F03LogP4 := by
  have hBridge1 : q11EdgeS002G022082F03LogP4 = N3.frac (23528846558482301039555612760583815259827341743236468636202979461922441466094879016481) (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001) := rfl
  have hBridge2 : q11EdgeS002G022082F03LogP3 = N3.frac (10683178334520081765193024666246211304620099927062182737921010489) (2270448032806461913132463970263797464381115629336435667855492196634291001) := rfl
  have hBridge3 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt4 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge8 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge10 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge9.trans hBridge8
  have hInt11 : (2270448032806461913132463970263797464381115629336435667855492196634291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10683178334520081765193024666246211304620099927062182737921010489 : Int) * (2202420087143409330729 : Int) * (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 : Int) = (23528846558482301039555612760583815259827341743236468636202979461922441466094879016481 : Int) * 2270448032806461913132463970263797464381115629336435667855492196634291001 * 1314328288325512469097001 := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogP3 * (q11EdgeS002G022082F03LogY ^ 2)) = N3.frac (23528846558482301039555612760583815259827341743236468636202979461922441466094879016481) (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23528846558482301039555612760583815259827341743236468636202979461922441466094879016481 : Int) * 2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 = (23528846558482301039555612760583815259827341743236468636202979461922441466094879016481 : Int) * 2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 := rfl
  have hBridge19 : (q11EdgeS002G022082F03LogP3 * (q11EdgeS002G022082F03LogY ^ 2)) = q11EdgeS002G022082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 3 q11EdgeS002G022082F03LogP3 q11EdgeS002G022082F03LogP4 q11EdgeS002G022082F03LogP3_exact hBridge19
theorem q11EdgeS002G022082F03LogP5_exact : (q11EdgeS002G022082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F03LogP5 := by
  have hBridge1 : q11EdgeS002G022082F03LogP5 = N3.frac (51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649) (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001) := rfl
  have hBridge2 : q11EdgeS002G022082F03LogP4 = N3.frac (23528846558482301039555612760583815259827341743236468636202979461922441466094879016481) (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001) := rfl
  have hBridge3 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt4 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge8 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge10 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge9.trans hBridge8
  have hInt11 : (2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23528846558482301039555612760583815259827341743236468636202979461922441466094879016481 : Int) * (2202420087143409330729 : Int) * (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 : Int) = (51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649 : Int) * 2984114076690544066739856233386971312788646116161995190676870293264275849792448440365714330388001 * 1314328288325512469097001 := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogP4 * (q11EdgeS002G022082F03LogY ^ 2)) = N3.frac (51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649) (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649 : Int) * 3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 = (51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649 : Int) * 3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 := rfl
  have hBridge19 : (q11EdgeS002G022082F03LogP4 * (q11EdgeS002G022082F03LogY ^ 2)) = q11EdgeS002G022082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 4 q11EdgeS002G022082F03LogP4 q11EdgeS002G022082F03LogP5 q11EdgeS002G022082F03LogP4_exact hBridge19
theorem q11EdgeS002G022082F03LogP6_exact : (q11EdgeS002G022082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F03LogP6 := by
  have hBridge1 : q11EdgeS002G022082F03LogP6 = N3.frac (114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121) (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001) := rfl
  have hBridge2 : q11EdgeS002G022082F03LogP5 = N3.frac (51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649) (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001) := rfl
  have hBridge3 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hInt4 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge8 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge10 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge9.trans hBridge8
  have hInt11 : (3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51820404287716496181275544847577887956911678664838811234811643505689705385439120864090902598814765970744649 : Int) * (2202420087143409330729 : Int) * (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 : Int) = (114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121 : Int) * 3922105546584749830197409382264477295295279814645817346377527814141277135061509510634080460840287955869482589246435485001 * 1314328288325512469097001 := rfl
  have hBridge15 : (q11EdgeS002G022082F03LogP5 * (q11EdgeS002G022082F03LogY ^ 2)) = N3.frac (114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121) (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121 : Int) * 5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 = (114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121 : Int) * 5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 := rfl
  have hBridge19 : (q11EdgeS002G022082F03LogP5 * (q11EdgeS002G022082F03LogY ^ 2)) = q11EdgeS002G022082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03LogY ^ 2) 5 q11EdgeS002G022082F03LogP5 q11EdgeS002G022082F03LogP6 q11EdgeS002G022082F03LogP5_exact hBridge19
def q11EdgeS002G022082F03LogPositive : QI := ⟨((3900684968283 : Rat) / 1099511627776), ((3900684968285 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082F03LogPositive_exact : logPos q11EdgeS002G022082F03LogArgument q11EdgeS002G022082F03LogK = q11EdgeS002G022082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082F03LogArgument q11EdgeS002G022082F03LogK q11EdgeS002G022082F03LogDown q11EdgeS002G022082F03LogUp q11EdgeS002G022082F03LogY q11EdgeS002G022082F03LogH0 q11EdgeS002G022082F03LogP6 q11EdgeS002G022082F03LogPositive
    q11EdgeS002G022082F03LogDown_exact q11EdgeS002G022082F03LogUp_exact q11EdgeS002G022082F03LogY_exact q11EdgeS002G022082F03LogH0_exact q11EdgeS002G022082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F03LogDown = N3.frac (596685762611) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G022082F03LogUp = N3.frac (1193371525223) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082F03LogY = N3.frac (46929948723) (1146441576499) := rfl
  have hBridge7 : q11EdgeS002G022082F03LogH0 = N3.frac (215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996) (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055) := rfl
  have hBridge8 : q11EdgeS002G022082F03LogP6 = N3.frac (114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121) (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (596685762611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596685762610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1146441576499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146441576498 rfl
  have hInt15 : (0 : Int) * 1146441576499 ≤ (46929948723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46929948723 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G022082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46929948723 : Int) * (215836418019816147396998327697133415170597909900967958602041720127381762316638591127575406642755263452047281579267583602996 : Int) * (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 : Int) = (10129192030225964995228541442943221848046030208903400305259804688684743133765222771340076585060378093242934893886570158384717869174108 : Int) * 1146441576499 * 215715805062161240660857516024546251241240389805519954050764029777770242428383023084874425346215837572821542408553951675055 := rfl
  have hBridge21 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0) = N3.frac (10129192030225964995228541442943221848046030208903400305259804688684743133765222771340076585060378093242934893886570158384717869174108) (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10129192030225964995228541442943221848046030208903400305259804688684743133765222771340076585060378093242934893886570158384717869174108 : Int) * (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 : Int) = (20258384060451929990457082885886443696092060417806800610519609377369486267530445542680153170120756186485869787773140316769435738348216 : Int) * 1 * 247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) = N3.frac (20258384060451929990457082885886443696092060417806800610519609377369486267530445542680153170120756186485869787773140316769435738348216) (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5909830970874621823873665435120055735098381859973250550026671117964459963732329469854501522039625111249113300981402866864854925561471419245020477276514994499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46929948723 : Int) * (114130299327159268047907677927224503881463640804930391507838879542262409791530697059565612182483559476885621681871717106848019121 : Int) * (5909830970874621823873665435120055735098381859973250550026671117964459963732329469854501522039625111249113300981402866864854925561471419245020477276514994499 : Int) = (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483 : Int) * 1146441576499 * 5154934269674732751759496370525964810443969296139439617857238935875523180372205380354045217602049480858752988938081852489229753099381465949582001 := rfl
  have hBridge31 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) = N3.frac (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483) (5909830970874621823873665435120055735098381859973250550026671117964459963732329469854501522039625111249113300981402866864854925561471419245020477276514994499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1146441576499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (46929948723 : Int) * (46929948723 : Int) * (1314328288325512469097001 : Int) = (2202420087143409330729 : Int) * 1146441576499 * 1146441576499 := rfl
  have hBridge36 : (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) = N3.frac (2202420087143409330729) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G022082F03LogY ^ 2) = (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogY) := pow_two q11EdgeS002G022082F03LogY
  have hBridge38 : (q11EdgeS002G022082F03LogY ^ 2) = N3.frac (2202420087143409330729) (1314328288325512469097001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1314328288325512469097001 - (2202420087143409330729 : Int) * 1) * (1314328288325512469097001 : Int) = (1312125868238369059766272 : Int) * 1 * 1314328288325512469097001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2)) = N3.frac (1312125868238369059766272) (1314328288325512469097001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5909830970874621823873665435120055735098381859973250550026671117964459963732329469854501522039625111249113300981402866864854925561471419245020477276514994499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1314328288325512469097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5899927866332560168150958835531180433937465655289380691650080883557372965024415194214273079786071186077952250888338332072496360263867710300369196264066121728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1312125868238369059766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483 : Int) * 1314328288325512469097001 * (5899927866332560168150958835531180433937465655289380691650080883557372965024415194214273079786071186077952250888338332072496360263867710300369196264066121728 : Int) = (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483 : Int) * 5909830970874621823873665435120055735098381859973250550026671117964459963732329469854501522039625111249113300981402866864854925561471419245020477276514994499 * (1312125868238369059766272 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))) = N3.frac (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483) (5899927866332560168150958835531180433937465655289380691650080883557372965024415194214273079786071186077952250888338332072496360263867710300369196264066121728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5899927866332560168150958835531180433937465655289380691650080883557372965024415194214273079786071186077952250888338332072496360263867710300369196264066121728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483 : Int) * (2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 : Int) = (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483 : Int) * 1 * 5899927866332560168150958835531180433937465655289380691650080883557372965024415194214273079786071186077952250888338332072496360263867710300369196264066121728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2)))) = N3.frac (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483) (2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G022082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G022082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G022082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G022082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1193371525223 : Int) * 549755813888 - (596685762611 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G022082F03LogUp - q11EdgeS002G022082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193371525222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (596685762611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1193371525222 : Int) = (1 : Int) * 1099511627776 * (596685762611 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G022082F03LogUp - q11EdgeS002G022082F03LogDown) / q11EdgeS002G022082F03LogDown) = N3.frac (1) (1193371525222) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20258384060451929990457082885886443696092060417806800610519609377369486267530445542680153170120756186485869787773140316769435738348216 : Int) * 2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 - (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483 : Int) * 247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445) * (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) = (13290774887213412241351744633828303213766024591780088047577118481517802568030714443389953120902895148291291730973156376690941090783164312628366039526209798811 : Int) * 247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 * 2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) = N3.frac (13290774887213412241351744633828303213766024591780088047577118481517802568030714443389953120902895148291291730973156376690941090783164312628366039526209798811) (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G022082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13290774887213412241351744633828303213766024591780088047577118481517802568030714443389953120902895148291291730973156376690941090783164312628366039526209798811 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520) * (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 : Int) = (10978690151593022468221463689194593693900018690518386919876326555369269878508853646987119840248542900874225276265639670223335789888841881688771380163834441025919521356786159 : Int) * 162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) + ((q11EdgeS002G022082F03LogK : Rat) * L2.lo)) = N3.frac (10978690151593022468221463689194593693900018690518386919876326555369269878508853646987119840248542900874225276265639670223335789888841881688771380163834441025919521356786159) (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20258384060451929990457082885886443696092060417806800610519609377369486267530445542680153170120756186485869787773140316769435738348216 : Int) * 2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 + (5356129095164225850742519632562644892866203133164273719047193269464148602926948732685861056378057565040762929266216702488339449502653532483 : Int) * 247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445) * (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) = (13290774887213412830525945101893146795443184173671026262859463129587911663221974084446299442867255743736007932559488531174863310067001586345705484818098371941 : Int) * 247305567631215097435367231272393959454148168052873584134359955373869097354604851088830946475362368710907246794451377901246315972532445 * 2949963933166280084075479417765590216968732827644690345825040441778686482512207597107136539893035593038976125444169166036248180131933855150184598132033060864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) = N3.frac (13290774887213412830525945101893146795443184173671026262859463129587911663221974084446299442867255743736007932559488531174863310067001586345705484818098371941) (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193371525222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((13290774887213412830525945101893146795443184173671026262859463129587911663221974084446299442867255743736007932559488531174863310067001586345705484818098371941 : Int) * 1193371525222 + (1 : Int) * 162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520) * (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) = (13290774887349370504138077586018120329147504240676916361205114847050872364434490849390052140522229043702012136509880890019224206367544312072746673371559968101 : Int) * 162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 * 1193371525222 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) + ((q11EdgeS002G022082F03LogUp - q11EdgeS002G022082F03LogDown) / q11EdgeS002G022082F03LogDown)) = N3.frac (13290774887349370504138077586018120329147504240676916361205114847050872364434490849390052140522229043702012136509880890019224206367544312072746673371559968101) (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G022082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13290774887349370504138077586018120329147504240676916361205114847050872364434490849390052140522229043702012136509880890019224206367544312072746673371559968101 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520) * (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 : Int) = (10978690151595615666303387613331910285897207954601912875520827247605890965421116802494955949453983250159640600553193634865173893184769435249111286539369108602829554859103761 : Int) * 162248016324145404624151367977107461933280305520457969020377224297827756538171417840892509694116957617143686899429304131993649907256362033260152897261818347520 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) + ((q11EdgeS002G022082F03LogUp - q11EdgeS002G022082F03LogDown) / q11EdgeS002G022082F03LogDown)) + ((q11EdgeS002G022082F03LogK : Rat) * L2.hi)) = N3.frac (10978690151595615666303387613331910285897207954601912875520827247605890965421116802494955949453983250159640600553193634865173893184769435249111286539369108602829554859103761) (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900684968283 : Int) * 3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 ≤ (10978690151593022468221463689194593693900018690518386919876326555369269878508853646987119840248542900874225276265639670223335789888841881688771380163834441025919521356786159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405026659133703705197532554307808845655748448000227087997606915262561331636151710622314451651111928660012609855745959726691433216603920703436082375125134174745746036752384 rfl
  have hInt114 : (10978690151593022468221463689194593693900018690518386919876326555369269878508853646987119840248542900874225276265639670223335789888841881688771380163834441025919521356786159 : Int) * 1099511627776 < ((3900684968283 : Int)+1) * 3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2689608661990285488225764716984066267512592340277550946601262871912192935830801907253595538547346888195297580334174544499872018688767974767376770432145265825254253963247615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) + ((q11EdgeS002G022082F03LogK : Rat) * L2.lo))) = N3.frac (3900684968283) 1099511627776 := root129_rdn_cert (3900684968283 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900684968285 : Int)-1) * 3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 < (10978690151595615666303387613331910285897207954601912875520827247605890965421116802494955949453983250159640600553193634865173893184769435249111286539369108602829554859103761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161642782211489341792737894498356301716563975953380357244794557116638872660298448650620899129654735428069580455587243065863028209986720048185919375255342614666589593665535 rfl
  have hInt118 : (10978690151595615666303387613331910285897207954601912875520827247605890965421116802494955949453983250159640600553193634865173893184769435249111286539369108602829554859103761 : Int) * 1099511627776 ≤ (3900684968285 : Int) * 3094635321123989193423297271291875113168340788277778034598869787174754267466953617875909990198458816855310190189920504226563451905371895470812852807270400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2932992538912499851630559376793518811451776812324397677354075230058115394806655169225289091068804081427240609734333261160700423695385175422626933432015057385333410406334464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) + ((q11EdgeS002G022082F03LogUp - q11EdgeS002G022082F03LogDown) / q11EdgeS002G022082F03LogDown)) + ((q11EdgeS002G022082F03LogK : Rat) * L2.hi))) = N3.frac (3900684968285) 1099511627776 := root129_rup_cert (3900684968285 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G022082F03LogPositive.lo = N3.frac (3900684968283) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G022082F03LogPositive.hi = N3.frac (3900684968285) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900684968283 : Int) * 1099511627776 = (3900684968283 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) + ((q11EdgeS002G022082F03LogK : Rat) * L2.lo))) = q11EdgeS002G022082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900684968285 : Int) * 1099511627776 = (3900684968285 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F03LogY * q11EdgeS002G022082F03LogP6) / ((1 : Rat) - (q11EdgeS002G022082F03LogY ^ 2))))) + ((q11EdgeS002G022082F03LogUp - q11EdgeS002G022082F03LogDown) / q11EdgeS002G022082F03LogDown)) + ((q11EdgeS002G022082F03LogK : Rat) * L2.hi))) = q11EdgeS002G022082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G022082F03LogValue : QI := ⟨((3900684968283 : Rat) / 1099511627776), ((3900684968285 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082F03LogValue_exact : logI q11EdgeS002G022082F03LogArgument = q11EdgeS002G022082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082F03LogArgument q11EdgeS002G022082F03LogK q11EdgeS002G022082F03LogPositive q11EdgeS002G022082F03LogValue q11EdgeS002G022082F03LogK_exact q11EdgeS002G022082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F03LogArgument = N3.frac (879102942285937308180399937286644824491298921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (879102942285937308180399937286644824491298921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879102942285937308180399937286644824491298920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F03LogPositive.lo = N3.frac (3900684968283) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G022082F03LogPositive.hi = N3.frac (3900684968285) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082F03LogValue.lo = N3.frac (3900684968283) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G022082F03LogValue.hi = N3.frac (3900684968285) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3900684968283 : Int) * 1099511627776 = (3900684968283 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G022082F03LogPositive.lo = q11EdgeS002G022082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3900684968285 : Int) * 1099511627776 = (3900684968285 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082F03LogPositive.hi = q11EdgeS002G022082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082F03AtanMagnitude : Rat := ((9878648723807470694863 : Rat) / 300672729150000000000)
def q11EdgeS002G022082F03AtanReduced : Rat := ((300672729150000000000 : Rat) / 9878648723807470694863)
def q11EdgeS002G022082F03AtanRatio : Rat := ((300672729150000000000 : Rat) / 9878648723807470694863)
def q11EdgeS002G022082F03AtanDown : Rat := ((4183177921 : Rat) / 137438953472)
def q11EdgeS002G022082F03AtanUp : Rat := ((33465423369 : Rat) / 1099511627776)
def q11EdgeS002G022082F03AtanIndex : Nat := 0
theorem q11EdgeS002G022082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082F03AtanArgument = q11EdgeS002G022082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082F03AtanArgument = N3.frac (9878648723807470694863) (300672729150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt5 : (0 : Int) * 300672729150000000000 ≤ (9878648723807470694863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9878648723807470694863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082F03AtanMagnitude = N3.frac (9878648723807470694863) (300672729150000000000) := rfl
  have hInt8 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9878648723807470694863 : Int) * 300672729150000000000 = (9878648723807470694863 : Int) * 300672729150000000000 := rfl
  have hBridge11 : q11EdgeS002G022082F03AtanArgument = q11EdgeS002G022082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082F03AtanMagnitude = q11EdgeS002G022082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G022082F03AtanMagnitude = N3.frac (9878648723807470694863) (300672729150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt5 : (1 : Int) * 300672729150000000000 < (9878648723807470694863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9577975994657470694862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 300672729150000000000 * (9878648723807470694863 : Int) = (300672729150000000000 : Int) * 1 * (9878648723807470694863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082F03AtanMagnitude) = N3.frac (300672729150000000000) (9878648723807470694863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082F03AtanReduced = N3.frac (300672729150000000000) (9878648723807470694863) := rfl
  have hInt14 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (300672729150000000000 : Int) * 9878648723807470694863 = (300672729150000000000 : Int) * 9878648723807470694863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082F03AtanMagnitude) = q11EdgeS002G022082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082F03AtanIndex_exact : atIdx q11EdgeS002G022082F03AtanReduced = q11EdgeS002G022082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G022082F03AtanReduced = N3.frac (300672729150000000000) (9878648723807470694863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9878648723807470694863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9878648723807470694862 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (300672729150000000000 : Int) * 8 < (1 : Int) * 9878648723807470694863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7473266890607470694862 rfl
  have hBridge13 : q11EdgeS002G022082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082F03AtanIndex]
theorem q11EdgeS002G022082F03AtanRatio_exact : (q11EdgeS002G022082F03AtanReduced - (q11EdgeS002G022082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082F03AtanReduced * ((q11EdgeS002G022082F03AtanIndex : Rat) / 4)) = q11EdgeS002G022082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G022082F03AtanReduced = N3.frac (300672729150000000000) (9878648723807470694863) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((300672729150000000000 : Int) * 1 - (0 : Int) * 9878648723807470694863) * (9878648723807470694863 : Int) = (300672729150000000000 : Int) * 9878648723807470694863 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082F03AtanReduced - ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (300672729150000000000) (9878648723807470694863) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300672729150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9878648723807470694863 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082F03AtanReduced * ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082F03AtanReduced * ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (300672729150000000000 : Int) * 1 * (9878648723807470694863 : Int) = (300672729150000000000 : Int) * 9878648723807470694863 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F03AtanReduced - ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F03AtanReduced * ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (300672729150000000000) (9878648723807470694863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082F03AtanRatio = N3.frac (300672729150000000000) (9878648723807470694863) := rfl
  have hInt35 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9878648723807470694863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (300672729150000000000 : Int) * 9878648723807470694863 = (300672729150000000000 : Int) * 9878648723807470694863 := rfl
  have hBridge38 : ((q11EdgeS002G022082F03AtanReduced - ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F03AtanReduced * ((q11EdgeS002G022082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082F03AtanDown_exact : rdn q11EdgeS002G022082F03AtanRatio = q11EdgeS002G022082F03AtanDown := by
  have hBridge1 : q11EdgeS002G022082F03AtanRatio = N3.frac (300672729150000000000) (9878648723807470694863) := rfl
  have hInt2 : 0 < (9878648723807470694863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33465423368 : Int) * 9878648723807470694863 ≤ (300672729150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9598957145556562241416 rfl
  have hInt4 : (300672729150000000000 : Int) * 1099511627776 < ((33465423368 : Int)+1) * 9878648723807470694863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279691578250908453446 rfl
  have hBridge5 : (rdn q11EdgeS002G022082F03AtanRatio) = N3.frac (33465423368) 1099511627776 := root129_rdn_cert (33465423368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33465423368 : Int) * 137438953472 = (4183177921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082F03AtanRatio) = q11EdgeS002G022082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082F03AtanUp_exact : rup q11EdgeS002G022082F03AtanRatio = q11EdgeS002G022082F03AtanUp := by
  have hBridge1 : q11EdgeS002G022082F03AtanRatio = N3.frac (300672729150000000000) (9878648723807470694863) := rfl
  have hInt2 : 0 < (9878648723807470694863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33465423369 : Int)-1) * 9878648723807470694863 < (300672729150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9598957145556562241415 rfl
  have hInt4 : (300672729150000000000 : Int) * 1099511627776 ≤ (33465423369 : Int) * 9878648723807470694863 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279691578250908453447 rfl
  have hBridge5 : (rup q11EdgeS002G022082F03AtanRatio) = N3.frac (33465423369) 1099511627776 := root129_rup_cert (33465423369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F03AtanUp = N3.frac (33465423369) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33465423369 : Int) * 1099511627776 = (33465423369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082F03AtanRatio) = q11EdgeS002G022082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082F03AtanH0 : Rat := ((8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G022082F03AtanH1 : Rat := ((146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G022082F03AtanH2 : Rat := ((4667722282629851563689251148127623859598557281944130073037834217419077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G022082F03AtanH3 : Rat := ((35298947617812950949709223812721145331266647359 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G022082F03AtanH4 : Rat := ((207626634448595712462455 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G022082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F03AtanP1 : Rat := ((17498977518741882241 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G022082F03AtanP2 : Rat := ((306214214201433801637075304935511182081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G022082F03AtanP3 : Rat := ((5358435650230101305670266090511167510984338851200811323521 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G022082F03AtanP4 : Rat := ((93767144979001582523233431961240356416941697395832398076486027046589935490561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G022082F03AtanP5 : Rat := ((1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G022082F03AtanP6 : Rat := ((28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G022082F03AtanH6_exact : hsum (-q11EdgeS002G022082F03AtanDown ^ 2) 6 0 = q11EdgeS002G022082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge8 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (-17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082F03AtanH5_exact : hsum (-q11EdgeS002G022082F03AtanDown ^ 2) 5 1 = q11EdgeS002G022082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge8 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (-17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17498977518741882241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH6)) = q11EdgeS002G022082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F03AtanDown ^ 2) 5 0 q11EdgeS002G022082F03AtanH6 q11EdgeS002G022082F03AtanH5 q11EdgeS002G022082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb97d37c1c4c3d77 : q11EdgeS002G022082F03AtanH4 = N3.frac (207626634448595712462455) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanH4_exact : hsum (-q11EdgeS002G022082F03AtanDown ^ 2) 4 2 = q11EdgeS002G022082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge8 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (-17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F03AtanH4 = N3.frac (207626634448595712462455) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fb97d37c1c4c3d77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17498977518741882241 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-17498977518741882241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH5) = N3.frac (-17498977518741882241) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-17498977518741882241 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207626634448595712462455 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH5)) = N3.frac (207626634448595712462455) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207626634448595712462455 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207626634448595712462455 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH5)) = q11EdgeS002G022082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F03AtanDown ^ 2) 4 1 q11EdgeS002G022082F03AtanH5 q11EdgeS002G022082F03AtanH4 q11EdgeS002G022082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4be9d9340bd6b0a : q11EdgeS002G022082F03AtanH3 = N3.frac (35298947617812950949709223812721145331266647359) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanH3_exact : hsum (-q11EdgeS002G022082F03AtanDown ^ 2) 3 3 = q11EdgeS002G022082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge8 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (-17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F03AtanH3 = N3.frac (35298947617812950949709223812721145331266647359) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b4be9d9340bd6b0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F03AtanH4 = N3.frac (207626634448595712462455) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fb97d37c1c4c3d77
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17498977518741882241 : Int) * (207626634448595712462455 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3633253808508015211907704450551327743761655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH4) = N3.frac (-3633253808508015211907704450551327743761655) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3633253808508015211907704450551327743761655 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35298947617812950949709223812721145331266647359 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH4)) = N3.frac (35298947617812950949709223812721145331266647359) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35298947617812950949709223812721145331266647359 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35298947617812950949709223812721145331266647359 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH4)) = q11EdgeS002G022082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F03AtanDown ^ 2) 3 2 q11EdgeS002G022082F03AtanH4 q11EdgeS002G022082F03AtanH3 q11EdgeS002G022082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57ff2ccef5e53a43 : q11EdgeS002G022082F03AtanH2 = N3.frac (4667722282629851563689251148127623859598557281944130073037834217419077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanH2_exact : hsum (-q11EdgeS002G022082F03AtanDown ^ 2) 2 4 = q11EdgeS002G022082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge8 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (-17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F03AtanH2 = N3.frac (4667722282629851563689251148127623859598557281944130073037834217419077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_57ff2ccef5e53a43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F03AtanH3 = N3.frac (35298947617812950949709223812721145331266647359) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b4be9d9340bd6b0a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17498977518741882241 : Int) * (35298947617812950949709223812721145331266647359 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-617695490799356147361843139705430921815597852204821862673251651519 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH3) = N3.frac (-617695490799356147361843139705430921815597852204821862673251651519) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-617695490799356147361843139705430921815597852204821862673251651519 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667722282629851563689251148127623859598557281944130073037834217419077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH3)) = N3.frac (4667722282629851563689251148127623859598557281944130073037834217419077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667722282629851563689251148127623859598557281944130073037834217419077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667722282629851563689251148127623859598557281944130073037834217419077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH3)) = q11EdgeS002G022082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F03AtanDown ^ 2) 2 3 q11EdgeS002G022082F03AtanH3 q11EdgeS002G022082F03AtanH2 q11EdgeS002G022082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_92b2f2ea34d63ece : q11EdgeS002G022082F03AtanH1 = N3.frac (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanH1_exact : hsum (-q11EdgeS002G022082F03AtanDown ^ 2) 1 5 = q11EdgeS002G022082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge8 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (-17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F03AtanH1 = N3.frac (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_92b2f2ea34d63ece
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F03AtanH2 = N3.frac (4667722282629851563689251148127623859598557281944130073037834217419077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_57ff2ccef5e53a43
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17498977518741882241 : Int) * (4667722282629851563689251148127623859598557281944130073037834217419077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-81680367287470314696078420630908113583260286924939566516852338989408354534316232080911557 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH2) = N3.frac (-81680367287470314696078420630908113583260286924939566516852338989408354534316232080911557) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-81680367287470314696078420630908113583260286924939566516852338989408354534316232080911557 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH2)) = N3.frac (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH2)) = q11EdgeS002G022082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F03AtanDown ^ 2) 1 4 q11EdgeS002G022082F03AtanH2 q11EdgeS002G022082F03AtanH1 q11EdgeS002G022082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1db14a8989df674a : q11EdgeS002G022082F03AtanH0 = N3.frac (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanH0_exact : hsum (-q11EdgeS002G022082F03AtanDown ^ 2) 0 6 = q11EdgeS002G022082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge8 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (-17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F03AtanH0 = N3.frac (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1db14a8989df674a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F03AtanH1 = N3.frac (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_92b2f2ea34d63ece
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17498977518741882241 : Int) * (146966854174358244037807344711421077887319614380834833526279536348779991722131552245533086523 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2571769677197311463623141365944027041402301436888338462947747842498103076692679993657802302267850458383330138043 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH1) = N3.frac (-2571769677197311463623141365944027041402301436888338462947747842498103076692679993657802302267850458383330138043) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2571769677197311463623141365944027041402301436888338462947747842498103076692679993657802302267850458383330138043 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH1)) = N3.frac (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F03AtanDown ^ 2)) * q11EdgeS002G022082F03AtanH1)) = q11EdgeS002G022082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F03AtanDown ^ 2) 0 5 q11EdgeS002G022082F03AtanH1 q11EdgeS002G022082F03AtanH0 q11EdgeS002G022082F03AtanH1_exact hBridge33
theorem q11EdgeS002G022082F03AtanP0_exact : (q11EdgeS002G022082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6c5a707d121980b : q11EdgeS002G022082F03AtanP1 = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanP1_exact : (q11EdgeS002G022082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G022082F03AtanP1 = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c6c5a707d121980b
  have hBridge2 : q11EdgeS002G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge10 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17498977518741882241 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03AtanP0 * (q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17498977518741882241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (17498977518741882241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F03AtanP0 * (q11EdgeS002G022082F03AtanDown ^ 2)) = q11EdgeS002G022082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03AtanDown ^ 2) 0 q11EdgeS002G022082F03AtanP0 q11EdgeS002G022082F03AtanP1 q11EdgeS002G022082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1814712fc6441d49 : q11EdgeS002G022082F03AtanP2 = N3.frac (306214214201433801637075304935511182081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanP2_exact : (q11EdgeS002G022082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G022082F03AtanP2 = N3.frac (306214214201433801637075304935511182081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1814712fc6441d49
  have hBridge2 : q11EdgeS002G022082F03AtanP1 = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c6c5a707d121980b
  have hBridge3 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge10 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17498977518741882241 : Int) * (17498977518741882241 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (306214214201433801637075304935511182081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03AtanP1 * (q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (306214214201433801637075304935511182081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306214214201433801637075304935511182081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (306214214201433801637075304935511182081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F03AtanP1 * (q11EdgeS002G022082F03AtanDown ^ 2)) = q11EdgeS002G022082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03AtanDown ^ 2) 1 q11EdgeS002G022082F03AtanP1 q11EdgeS002G022082F03AtanP2 q11EdgeS002G022082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_267d3e8abcb02ced : q11EdgeS002G022082F03AtanP3 = N3.frac (5358435650230101305670266090511167510984338851200811323521) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanP3_exact : (q11EdgeS002G022082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G022082F03AtanP3 = N3.frac (5358435650230101305670266090511167510984338851200811323521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_267d3e8abcb02ced
  have hBridge2 : q11EdgeS002G022082F03AtanP2 = N3.frac (306214214201433801637075304935511182081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1814712fc6441d49
  have hBridge3 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge10 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306214214201433801637075304935511182081 : Int) * (17498977518741882241 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5358435650230101305670266090511167510984338851200811323521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03AtanP2 * (q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (5358435650230101305670266090511167510984338851200811323521) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5358435650230101305670266090511167510984338851200811323521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5358435650230101305670266090511167510984338851200811323521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F03AtanP2 * (q11EdgeS002G022082F03AtanDown ^ 2)) = q11EdgeS002G022082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03AtanDown ^ 2) 2 q11EdgeS002G022082F03AtanP2 q11EdgeS002G022082F03AtanP3 q11EdgeS002G022082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b1331ea8474c81a9 : q11EdgeS002G022082F03AtanP4 = N3.frac (93767144979001582523233431961240356416941697395832398076486027046589935490561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanP4_exact : (q11EdgeS002G022082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G022082F03AtanP4 = N3.frac (93767144979001582523233431961240356416941697395832398076486027046589935490561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b1331ea8474c81a9
  have hBridge2 : q11EdgeS002G022082F03AtanP3 = N3.frac (5358435650230101305670266090511167510984338851200811323521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_267d3e8abcb02ced
  have hBridge3 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge10 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5358435650230101305670266090511167510984338851200811323521 : Int) * (17498977518741882241 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (93767144979001582523233431961240356416941697395832398076486027046589935490561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03AtanP3 * (q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (93767144979001582523233431961240356416941697395832398076486027046589935490561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93767144979001582523233431961240356416941697395832398076486027046589935490561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (93767144979001582523233431961240356416941697395832398076486027046589935490561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F03AtanP3 * (q11EdgeS002G022082F03AtanDown ^ 2)) = q11EdgeS002G022082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03AtanDown ^ 2) 3 q11EdgeS002G022082F03AtanP3 q11EdgeS002G022082F03AtanP4 q11EdgeS002G022082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dafaf4a9f696710b : q11EdgeS002G022082F03AtanP5 = N3.frac (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanP5_exact : (q11EdgeS002G022082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G022082F03AtanP5 = N3.frac (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_dafaf4a9f696710b
  have hBridge2 : q11EdgeS002G022082F03AtanP4 = N3.frac (93767144979001582523233431961240356416941697395832398076486027046589935490561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b1331ea8474c81a9
  have hBridge3 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge10 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93767144979001582523233431961240356416941697395832398076486027046589935490561 : Int) * (17498977518741882241 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03AtanP4 * (q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F03AtanP4 * (q11EdgeS002G022082F03AtanDown ^ 2)) = q11EdgeS002G022082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03AtanDown ^ 2) 4 q11EdgeS002G022082F03AtanP4 q11EdgeS002G022082F03AtanP5 q11EdgeS002G022082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f96503aefa91f27 : q11EdgeS002G022082F03AtanP6 = N3.frac (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanP6_exact : (q11EdgeS002G022082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G022082F03AtanP6 = N3.frac (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3f96503aefa91f27
  have hBridge2 : q11EdgeS002G022082F03AtanP5 = N3.frac (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_dafaf4a9f696710b
  have hBridge3 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4183177921 : Int) * (4183177921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17498977518741882241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F03AtanDown ^ 2) = (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanDown) := pow_two q11EdgeS002G022082F03AtanDown
  have hBridge10 : (q11EdgeS002G022082F03AtanDown ^ 2) = N3.frac (17498977518741882241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1640829161984159454309677130540610497403895817804669717666819435274804762864907992957380829027201 : Int) * (17498977518741882241 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F03AtanP5 * (q11EdgeS002G022082F03AtanDown ^ 2)) = N3.frac (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F03AtanP5 * (q11EdgeS002G022082F03AtanDown ^ 2)) = q11EdgeS002G022082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F03AtanDown ^ 2) 5 q11EdgeS002G022082F03AtanP5 q11EdgeS002G022082F03AtanP6 q11EdgeS002G022082F03AtanP5_exact hBridge19
def q11EdgeS002G022082F03AtanSeries : QI := ⟨((658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Rat) / (3465 * 2 ^ 481)), ((658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Rat) / (3465 * 2 ^ 481))⟩
def q11EdgeS002G022082F03AtanShifted : QI := ⟨((658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Rat) / (3465 * 2 ^ 481)), ((658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Rat) / (3465 * 2 ^ 481))⟩
def q11EdgeS002G022082F03AtanPositive : QI := ⟨((635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703 : Rat) / (66089630126953125 * 2 ^ 481)), ((635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321 : Rat) / (66089630126953125 * 2 ^ 481))⟩
def q11EdgeS002G022082F03AtanValue : QI := ⟨((423413432765 : Rat) / 274877906944), ((846826865531 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_12e6206934e30784 : q11EdgeS002G022082F03AtanSeries.lo = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbb57df8d7f0a7e6 : q11EdgeS002G022082F03AtanSeries.hi = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanSeries_exact : atser q11EdgeS002G022082F03AtanRatio = q11EdgeS002G022082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082F03AtanRatio q11EdgeS002G022082F03AtanDown q11EdgeS002G022082F03AtanUp q11EdgeS002G022082F03AtanH0 q11EdgeS002G022082F03AtanP6 q11EdgeS002G022082F03AtanSeries
    q11EdgeS002G022082F03AtanDown_exact q11EdgeS002G022082F03AtanUp_exact q11EdgeS002G022082F03AtanH0_exact q11EdgeS002G022082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F03AtanDown = N3.frac (4183177921) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G022082F03AtanUp = N3.frac (33465423369) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082F03AtanH0 = N3.frac (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1db14a8989df674a
  have hBridge7 : q11EdgeS002G022082F03AtanP6 = N3.frac (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3f96503aefa91f27
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4183177921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4183177921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4183177921 : Int) * (8330433080817606794404716332938110040011899491297655893985833785709224671473956414766500435806633070891407074306117 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (34847683736044221370413395702214786978846204529267485774777056579154673971738333000767542993503185287501361861860555029642757 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanH0) = N3.frac (34847683736044221370413395702214786978846204529267485774777056579154673971738333000767542993503185287501361861860555029642757) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4183177921 : Int) * (28712832617656888578883148539633494657657487938700266416310536782846761991196372848211400981385226016396255727837441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (120110887455550931056741053809958228283984257125494755909528031749662946287914663273921816925808409467383600947759368268340161 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanP6) = N3.frac (120110887455550931056741053809958228283984257125494755909528031749662946287914663273921816925808409467383600947759368268340161) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (120110887455550931056741053809958228283984257125494755909528031749662946287914663273921816925808409467383600947759368268340161 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (9239299035042379312057004139227556021844942855807288916117540903820226637531897174917062840446800728260276995981489866795397 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanP6) / (13 : Rat)) = N3.frac (9239299035042379312057004139227556021844942855807288916117540903820226637531897174917062840446800728260276995981489866795397) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((34847683736044221370413395702214786978846204529267485774777056579154673971738333000767542993503185287501361861860555029642757 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (9239299035042379312057004139227556021844942855807288916117540903820226637531897174917062840446800728260276995981489866795397 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanH0) - ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanP6) / (13 : Rat))) = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((34847683736044221370413395702214786978846204529267485774777056579154673971738333000767542993503185287501361861860555029642757 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (9239299035042379312057004139227556021844942855807288916117540903820226637531897174917062840446800728260276995981489866795397 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (658254134722947550587498678753706047000225302160980236034062002055245239107594352122011953191290762993239262321384981580022735398186730491660450093 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanH0) + ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanP6) / (13 : Rat))) = N3.frac (658254134722947550587498678753706047000225302160980236034062002055245239107594352122011953191290762993239262321384981580022735398186730491660450093) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33465423369 : Int) * 137438953472 - (4183177921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G022082F03AtanUp - q11EdgeS002G022082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((658254134722947550587498678753706047000225302160980236034062002055245239107594352122011953191290762993239262321384981580022735398186730491660450093 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 481 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanH0) + ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F03AtanUp - q11EdgeS002G022082F03AtanDown)) = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082F03AtanSeries.lo = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12e6206934e30784
  have hBridge52 : q11EdgeS002G022082F03AtanSeries.hi = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cbb57df8d7f0a7e6
  have hInt53 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanH0) - ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanP6) / (13 : Rat))) = q11EdgeS002G022082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanH0) + ((q11EdgeS002G022082F03AtanDown * q11EdgeS002G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F03AtanUp - q11EdgeS002G022082F03AtanDown)) = q11EdgeS002G022082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_47fd81a5b66b560d : q11EdgeS002G022082F03AtanShifted.lo = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de71026c859c242a : q11EdgeS002G022082F03AtanShifted.hi = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanShifted_exact : atanS q11EdgeS002G022082F03AtanReduced = q11EdgeS002G022082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082F03AtanReduced q11EdgeS002G022082F03AtanRatio q11EdgeS002G022082F03AtanIndex q11EdgeS002G022082F03AtanSeries q11EdgeS002G022082F03AtanShifted
    q11EdgeS002G022082F03AtanIndex_exact q11EdgeS002G022082F03AtanRatio_exact q11EdgeS002G022082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F03AtanSeries.lo = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12e6206934e30784
  have hBridge5 : q11EdgeS002G022082F03AtanSeries.hi = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cbb57df8d7f0a7e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * 1) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * 1 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082F03AtanSeries.lo) = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * 1) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * 1 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082F03AtanSeries.hi) = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082F03AtanShifted.lo = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47fd81a5b66b560d
  have hBridge17 : q11EdgeS002G022082F03AtanShifted.hi = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de71026c859c242a
  have hInt18 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082F03AtanSeries.lo) = q11EdgeS002G022082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082F03AtanSeries.hi) = q11EdgeS002G022082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ef3146c1e4096b74 : q11EdgeS002G022082F03AtanPositive.lo = N3.frac (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27584c06c57b4dde : q11EdgeS002G022082F03AtanPositive.hi = N3.frac (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F03AtanPositive_exact : atanP q11EdgeS002G022082F03AtanMagnitude = q11EdgeS002G022082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082F03AtanMagnitude q11EdgeS002G022082F03AtanReduced q11EdgeS002G022082F03AtanShifted q11EdgeS002G022082F03AtanPositive
    q11EdgeS002G022082F03AtanReduced_exact q11EdgeS002G022082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F03AtanMagnitude = N3.frac (9878648723807470694863) (300672729150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt7 : (1 : Int) * 300672729150000000000 < (9878648723807470694863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9577975994657470694862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082F03AtanShifted.lo = N3.frac (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47fd81a5b66b560d
  have hBridge24 : q11EdgeS002G022082F03AtanShifted.hi = N3.frac (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de71026c859c242a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) - (658254134742623301991282099658029539143443549907350293180792916733959016765101501601019170412581794170764190092229060778192362793028116387310057773 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) = (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703 : Int) * 100000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F03AtanShifted.hi) = N3.frac (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) - (658254134722947550523470336440862358367670263476133272802676548064500726918899793658537782593194715571064016837088652533179015816035005714768348883 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) = (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321 : Int) * 200000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F03AtanShifted.lo) = N3.frac (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082F03AtanPositive.lo = N3.frac (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ef3146c1e4096b74
  have hBridge46 : q11EdgeS002G022082F03AtanPositive.hi = N3.frac (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_27584c06c57b4dde
  have hInt47 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) = (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F03AtanShifted.hi) = q11EdgeS002G022082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) = (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F03AtanShifted.lo) = q11EdgeS002G022082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082F03AtanValue_exact : atanI q11EdgeS002G022082F03AtanArgument = q11EdgeS002G022082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082F03AtanArgument q11EdgeS002G022082F03AtanMagnitude q11EdgeS002G022082F03AtanPositive q11EdgeS002G022082F03AtanValue
    q11EdgeS002G022082F03AtanMagnitude_exact q11EdgeS002G022082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F03AtanArgument = N3.frac (9878648723807470694863) (300672729150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt7 : (0 : Int) * 300672729150000000000 ≤ (9878648723807470694863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9878648723807470694863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F03AtanPositive.lo = N3.frac (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ef3146c1e4096b74
  have hBridge10 : q11EdgeS002G022082F03AtanPositive.hi = N3.frac (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_27584c06c57b4dde
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1693653731060 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) ≤ (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108553404894025726144390115039181261108931958165125490987304576031586765669640875286189199854307452471616549536266815190230129735004314787126552107228299450646528 rfl
  have hInt13 : (635603137520446770562900081566819168035264003893992782614728340249024462472780568902307788511138031101173712455399355912897008873733050265954268748632914641445703 : Int) * 1099511627776 < ((1693653731060 : Int)+1) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 304077009185446361019048086912163085869022622688684820815634986388377569772348560814460086305780120773195474249731489113233891403329345666147047892771700549353471 rfl
  have hBridge14 : (rdn q11EdgeS002G022082F03AtanPositive.lo) = N3.frac (1693653731060) 1099511627776 := root129_rdn_cert (1693653731060 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1693653731062 : Int)-1) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) < (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 108553408505257078797064103989722365890499956997523104971126827398959390468179434376011886823510230632298280974295289382115798137480111940964329493184969070084095 rfl
  have hInt17 : (635603137520822055741580126703950216458900357013719921761004915229050698820426738499809553162808333632165624910505908133159562091436866682806628162681821713243321 : Int) * 1099511627776 ≤ (1693653731062 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 304077005574215008366374097961621981087454623856287206831812735021004944973810001724637399336577342612513742811703014921348223000853548512309270506815030929915904 rfl
  have hBridge18 : (rup q11EdgeS002G022082F03AtanPositive.hi) = N3.frac (1693653731062) 1099511627776 := root129_rup_cert (1693653731062 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082F03AtanValue.lo = N3.frac (423413432765) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G022082F03AtanValue.hi = N3.frac (846826865531) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693653731060 : Int) * 274877906944 = (423413432765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082F03AtanPositive.lo) = q11EdgeS002G022082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693653731062 : Int) * 549755813888 = (846826865531 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082F03AtanPositive.hi) = q11EdgeS002G022082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082F03 : EV := ⟨⟨((5315587652971 : Rat) / 1099511627776), ((2657793826489 : Rat) / 549755813888)⟩, ⟨((3900684968283 : Rat) / 2199023255552), ((3900684968285 : Rat) / 2199023255552)⟩, ⟨((423413432765 : Rat) / 274877906944), ((846826865531 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G022082F03AtU_exact : edge q11EdgeS002G022082F03U q11EdgeS002G022082Y = q11EdgeS002G022082F03 := by
  refine q11Edge082_exact q11EdgeS002G022082F03U q11EdgeS002G022082Y q11EdgeS002G022082F03LogArgument q11EdgeS002G022082F03AtanArgument q11EdgeS002G022082F03LogValue q11EdgeS002G022082F03AtanValue q11EdgeS002G022082F03
    q11EdgeS002G022082F03LogArgument_exact q11EdgeS002G022082F03AtanArgument_exact q11EdgeS002G022082F03LogValue_exact q11EdgeS002G022082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F03U = N3.frac (29635946171422412084589) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (29635946171422412084589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29635946171422412084589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082F03LogValue.lo = N3.frac (3900684968283) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G022082F03LogValue.hi = N3.frac (3900684968285) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3900684968283 : Int) * (2199023255552 : Int) = (3900684968283 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.lo) = N3.frac (3900684968283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3900684968285 : Int) * (2199023255552 : Int) = (3900684968285 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.hi) = N3.frac (3900684968285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082F03AtanValue.lo = N3.frac (423413432765) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G022082F03AtanValue.hi = N3.frac (846826865531) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3900684968283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701661712731 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.lo) - (1 : Rat)) = N3.frac (1701661712731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29635946171422412084589 : Int) * (1701661712731 : Int) * (11063353201840088031771869839360000 : Int) = (50430354920466383874340989790202559 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.lo) - (1 : Rat))) = N3.frac (50430354920466383874340989790202559) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (423413432765 : Int) * (2160811172234392193705443328 : Int) = (596760339319793346561328125 : Int) * 1006206112091612161 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.lo) = N3.frac (596760339319793346561328125) (2160811172234392193705443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50430354920466383874340989790202559 : Int) * 2160811172234392193705443328 + (596760339319793346561328125 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (53485767857783725808734989790202559 : Int) * 11063353201840088031771869839360000 * 2160811172234392193705443328 := rfl
  have hBridge57 : ((q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.lo)) = N3.frac (53485767857783725808734989790202559) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3900684968285 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701661712733 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.hi) - (1 : Rat)) = N3.frac (1701661712733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (269837882971709464189557800960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29635946171422412084589 : Int) * (1701661712733 : Int) * (269837882971709464189557800960000 : Int) = (1230008656598186726016678893033457 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.hi) - (1 : Rat))) = N3.frac (1230008656598186726016678893033457) (269837882971709464189557800960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (846826865531 : Int) * (4321622344468784387410886656 : Int) = (1193520678640996096540546875 : Int) * 1006206112091612161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.hi) = N3.frac (1193520678640996096540546875) (4321622344468784387410886656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (269837882971709464189557800960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1230008656598186726016678893033457 : Int) * 4321622344468784387410886656 + (1193520678640996096540546875 : Int) * 269837882971709464189557800960000) * (11063353201840088031771869839360000 : Int) = (53485767857846605773827634614371737 : Int) * 269837882971709464189557800960000 * 4321622344468784387410886656 := rfl
  have hBridge77 : ((q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.hi)) = N3.frac (53485767857846605773827634614371737) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5315587652971 : Int) * 11063353201840088031771869839360000 ≤ (53485767857783725808734989790202559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693256458010185728631186112118784 rfl
  have hInt80 : (53485767857783725808734989790202559 : Int) * 1099511627776 < ((5315587652971 : Int)+1) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8370096743829902303140683727241215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.lo))) = N3.frac (5315587652971) 1099511627776 := root129_rdn_cert (5315587652971 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5315587652978 : Int)-1) * 11063353201840088031771869839360000 < (53485767857846605773827634614371737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5450390020481626805274176663846911 rfl
  have hInt84 : (53485767857846605773827634614371737 : Int) * 1099511627776 ≤ (5315587652978 : Int) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5612963181358461226497693175513088 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.hi))) = N3.frac (5315587652978) 1099511627776 := root129_rup_cert (5315587652978 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082F03.g.lo = N3.frac (5315587652971) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5315587652971 : Int) * 1099511627776 = (5315587652971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.lo))) = q11EdgeS002G022082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082F03.g.hi = N3.frac (2657793826489) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5315587652978 : Int) * 549755813888 = (2657793826489 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F03AtanValue.hi))) = q11EdgeS002G022082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082F03.l.lo = N3.frac (3900684968283) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3900684968283 : Int) * 2199023255552 = (3900684968283 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.lo) = q11EdgeS002G022082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082F03.l.hi = N3.frac (3900684968285) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3900684968285 : Int) * 2199023255552 = (3900684968285 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F03LogValue.hi) = q11EdgeS002G022082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082F03.a.lo = N3.frac (423413432765) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423413432765 : Int) * 274877906944 = (423413432765 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G022082F03AtanValue.lo = q11EdgeS002G022082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082F03.a.hi = N3.frac (846826865531) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846826865531 : Int) * 549755813888 = (846826865531 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G022082F03AtanValue.hi = q11EdgeS002G022082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082F03_exact : edge (q11EdgeS002G022082X + frequencyEdge 3) q11EdgeS002G022082Y = q11EdgeS002G022082F03 := by
  rw [q11EdgeS002G022082F03U_exact]
  exact q11EdgeS002G022082F03AtU_exact

end Li2Lean.P0.Q11Data
end
