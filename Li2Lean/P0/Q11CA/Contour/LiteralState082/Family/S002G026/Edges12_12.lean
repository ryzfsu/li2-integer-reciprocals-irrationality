/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G026.Coordinates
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
def q11EdgeS002G026082F03U : Rat := ((29644254253087787220429 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082F03LogArgument : Rat := ((879660478393869407948033070065144649834944041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082F03AtanArgument : Rat := ((29644254253087787220429 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082F03U_exact : q11EdgeS002G026082X + frequencyEdge 3 = q11EdgeS002G026082F03U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 2 + (7 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (29644254253087787220429 : Int) * 5033510732905781605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G026082X + frequencyEdge 3) = N3.frac (29644254253087787220429) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082F03U = N3.frac (29644254253087787220429) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29644254253087787220429 : Int) * 5033510732905781605000 = (29644254253087787220429 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X + frequencyEdge 3) = q11EdgeS002G026082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082F03LogArgument_exact : q11EdgeS002G026082F03U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082F03LogArgument := by
  have hBridge1 : q11EdgeS002G026082F03U = N3.frac (29644254253087787220429) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29644254253087787220429 : Int) * (29644254253087787220429 : Int) * (25336230298277698684051810035956376025000000 : Int) = (878781810221713361374130570065144649834944041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082F03U * q11EdgeS002G026082F03U) = N3.frac (878781810221713361374130570065144649834944041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03U ^ 2) = (q11EdgeS002G026082F03U * q11EdgeS002G026082F03U) := pow_two q11EdgeS002G026082F03U
  have hBridge8 : (q11EdgeS002G026082F03U ^ 2) = N3.frac (878781810221713361374130570065144649834944041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt10 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187474603310000000 : Int) * (187474603310000000 : Int) * (1013449211931107947362072401438255041 : Int) = (35146726886241862956100000000000000 : Int) * 1006702146581156321 * 1006702146581156321 := rfl
  have hBridge14 : (q11EdgeS002G026082Y * q11EdgeS002G026082Y) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G026082Y ^ 2) = (q11EdgeS002G026082Y * q11EdgeS002G026082Y) := pow_two q11EdgeS002G026082Y
  have hBridge16 : (q11EdgeS002G026082Y ^ 2) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := hBridge15.trans hBridge14
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((878781810221713361374130570065144649834944041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (879660478393869407948033070065144649834944041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082F03U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (879660478393869407948033070065144649834944041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082F03LogArgument = N3.frac (879660478393869407948033070065144649834944041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (879660478393869407948033070065144649834944041 : Int) * 25336230298277698684051810035956376025000000 = (879660478393869407948033070065144649834944041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082F03U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082F03AtanArgument_exact : q11EdgeS002G026082F03U / q11EdgeS002G026082Y = q11EdgeS002G026082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G026082F03U = N3.frac (29644254253087787220429) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29644254253087787220429 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (29644254253087787220429 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082F03U / q11EdgeS002G026082Y) = N3.frac (29644254253087787220429) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082F03AtanArgument = N3.frac (29644254253087787220429) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29644254253087787220429 : Int) * 937373016550000000000 = (29644254253087787220429 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082F03U / q11EdgeS002G026082Y) = q11EdgeS002G026082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082F03LogK : Int := 5
def q11EdgeS002G026082F03LogDown : Rat := ((1192951892781 : Rat) / 1099511627776)
def q11EdgeS002G026082F03LogUp : Rat := ((596475946391 : Rat) / 549755813888)
def q11EdgeS002G026082F03LogY : Rat := ((93440265005 : Rat) / 2292463520557)
theorem q11EdgeS002G026082F03LogK_exact : logRed q11EdgeS002G026082F03LogArgument = q11EdgeS002G026082F03LogK := by
  have hBridge1 : q11EdgeS002G026082F03LogArgument = N3.frac (879660478393869407948033070065144649834944041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6601065390589153588188045889016140609526439 : Int) * 879660478393869407948033070065144649834944041 + (229185489357885878316153051692454977337798043 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082F03LogArgument.num = (879660478393869407948033070065144649834944041 : Int) ∧ q11EdgeS002G026082F03LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (-6601065390589153588188045889016140609526439) (229185489357885878316153051692454977337798043) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 879660478393869407948033070065144649834944041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (879660478393869407948033070065144649834944041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 879660478393869407948033070065144649834944041 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810759369544886357889657921150604032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (879660478393869407948033070065144649834944041 : Int) * 1 * (810759369544886357889657921150604032800000000 : Int) = (879660478393869407948033070065144649834944041 : Int) * 25336230298277698684051810035956376025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082F03LogArgument / pow2z (5 : Int)) = N3.frac (879660478393869407948033070065144649834944041) (810759369544886357889657921150604032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (810759369544886357889657921150604032800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810759369544886357889657921150604032799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (879660478393869407948033070065144649834944041 : Int) * 3 ≤ (4 : Int) * 810759369544886357889657921150604032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604056042997937207714532474406982181695167877 rfl
  have hBridge42 : (q11EdgeS002G026082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (810759369544886357889657921150604032800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810759369544886357889657921150604032799999999 rfl
  have hInt45 : (2 : Int) * 810759369544886357889657921150604032800000000 ≤ (879660478393869407948033070065144649834944041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017462696091835508064783367894225883904832123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G026082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 879660478393869407948033070065144649834944041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G026082F03LogDown_exact : rdn (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK) = q11EdgeS002G026082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogArgument = N3.frac (879660478393869407948033070065144649834944041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810759369544886357889657921150604032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879660478393869407948033070065144649834944041 : Int) * 1 * (810759369544886357889657921150604032800000000 : Int) = (879660478393869407948033070065144649834944041 : Int) * 25336230298277698684051810035956376025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK) = N3.frac (879660478393869407948033070065144649834944041) (810759369544886357889657921150604032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810759369544886357889657921150604032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192951892781 : Int) * 810759369544886357889657921150604032800000000 ≤ (879660478393869407948033070065144649834944041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555803608098443103583118010705045028981282816 rfl
  have hInt18 : (879660478393869407948033070065144649834944041 : Int) * 1099511627776 < ((1192951892781 : Int)+1) * 810759369544886357889657921150604032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254955761446443254306539910445559003818717183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK)) = N3.frac (1192951892781) 1099511627776 := root129_rdn_cert (1192951892781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F03LogDown = N3.frac (1192951892781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192951892781 : Int) * 1099511627776 = (1192951892781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK)) = q11EdgeS002G026082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F03LogUp_exact : rup (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK) = q11EdgeS002G026082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogArgument = N3.frac (879660478393869407948033070065144649834944041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810759369544886357889657921150604032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879660478393869407948033070065144649834944041 : Int) * 1 * (810759369544886357889657921150604032800000000 : Int) = (879660478393869407948033070065144649834944041 : Int) * 25336230298277698684051810035956376025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK) = N3.frac (879660478393869407948033070065144649834944041) (810759369544886357889657921150604032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810759369544886357889657921150604032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192951892782 : Int)-1) * 810759369544886357889657921150604032800000000 < (879660478393869407948033070065144649834944041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555803608098443103583118010705045028981282815 rfl
  have hInt18 : (879660478393869407948033070065144649834944041 : Int) * 1099511627776 ≤ (1192951892782 : Int) * 810759369544886357889657921150604032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254955761446443254306539910445559003818717184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK)) = N3.frac (1192951892782) 1099511627776 := root129_rup_cert (1192951892782 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F03LogUp = N3.frac (596475946391) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192951892782 : Int) * 549755813888 = (596475946391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082F03LogArgument / pow2z q11EdgeS002G026082F03LogK)) = q11EdgeS002G026082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F03LogY_exact : logCoordinate q11EdgeS002G026082F03LogDown = q11EdgeS002G026082F03LogY := by
  have hBridge1 : q11EdgeS002G026082F03LogDown = N3.frac (1192951892781) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192951892781 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93440265005 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082F03LogDown - (1 : Rat)) = N3.frac (93440265005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192951892781 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292463520557 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082F03LogDown + (1 : Rat)) = N3.frac (2292463520557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93440265005 : Int) * 1099511627776 * (2292463520557 : Int) = (93440265005 : Int) * 1099511627776 * (2292463520557 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082F03LogDown - (1 : Rat)) / (q11EdgeS002G026082F03LogDown + (1 : Rat))) = N3.frac (93440265005) (2292463520557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082F03LogDown = ((q11EdgeS002G026082F03LogDown - (1 : Rat)) / (q11EdgeS002G026082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082F03LogDown = N3.frac (93440265005) (2292463520557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt23 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93440265005 : Int) * 2292463520557 = (93440265005 : Int) * 2292463520557 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082F03LogDown = q11EdgeS002G026082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082F03LogH0 : Rat := ((397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476 : Rat) / 396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651)
def q11EdgeS002G026082F03LogH1 : Rat := ((25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913 : Rat) / 75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099)
def q11EdgeS002G026082F03LogH2 : Rat := ((14386843752295891493303998628543103264283215797889773310038564173482999023776 : Rat) / 71848846536299584404507320914480400067284203199336056986943122082716403083255)
def q11EdgeS002G026082F03LogH3 : Rat := ((391118599905210202706943988759472303370763415505257 : Rat) / 2734292233394836369879225517699555481684417816318099)
def q11EdgeS002G026082F03LogH4 : Rat := ((57887858672048384026342964 : Rat) / 520283510315374881397434651)
def q11EdgeS002G026082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F03LogP1 : Rat := ((8731083124204627650025 : Rat) / 5255388993084594761590249)
def q11EdgeS002G026082F03LogP2 : Rat := ((76231812521770841419715983831354753882500625 : Rat) / 27619113468634710806860863815147025067519371882001)
def q11EdgeS002G026082F03LogP3 : Rat := ((665586291836364412768438763734281770155015705056040847864343765625 : Rat) / 145149184921817342231327921039354343570271117574416276741299236530740208249)
def q11EdgeS002G026082F03LogP4 : Rat := ((5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625 : Rat) / 762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001)
def q11EdgeS002G026082F03LogP5 : Rat := ((50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625 : Rat) / 4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249)
def q11EdgeS002G026082F03LogP6 : Rat := ((443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625 : Rat) / 21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001)
theorem q11EdgeS002G026082F03LogH6_exact : hsum (q11EdgeS002G026082F03LogY ^ 2) 6 0 = q11EdgeS002G026082F03LogH6 := by
  have hBridge1 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt2 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge6 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge8 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082F03LogH5_exact : hsum (q11EdgeS002G026082F03LogY ^ 2) 5 1 = q11EdgeS002G026082F03LogH5 := by
  have hBridge1 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt2 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge6 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge8 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8731083124204627650025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5255388993084594761590249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH6)) = q11EdgeS002G026082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 5 0 q11EdgeS002G026082F03LogH6 q11EdgeS002G026082F03LogH5 q11EdgeS002G026082F03LogH6_exact hBridge32
theorem q11EdgeS002G026082F03LogH4_exact : hsum (q11EdgeS002G026082F03LogY ^ 2) 4 2 = q11EdgeS002G026082F03LogH4 := by
  have hBridge1 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt2 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge6 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge8 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogH4 = N3.frac (57887858672048384026342964) (520283510315374881397434651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57809278923930542377492739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8731083124204627650025 : Int) * (1 : Int) * (57809278923930542377492739 : Int) = (8731083124204627650025 : Int) * 5255388993084594761590249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH5) = N3.frac (8731083124204627650025) (57809278923930542377492739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57809278923930542377492739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520283510315374881397434651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57809278923930542377492739 + (8731083124204627650025 : Int) * 9) * (520283510315374881397434651 : Int) = (57887858672048384026342964 : Int) * 9 * 57809278923930542377492739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH5)) = N3.frac (57887858672048384026342964) (520283510315374881397434651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520283510315374881397434651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520283510315374881397434651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57887858672048384026342964 : Int) * 520283510315374881397434651 = (57887858672048384026342964 : Int) * 520283510315374881397434651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH5)) = q11EdgeS002G026082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 4 1 q11EdgeS002G026082F03LogH5 q11EdgeS002G026082F03LogH4 q11EdgeS002G026082F03LogH5_exact hBridge32
theorem q11EdgeS002G026082F03LogH3_exact : hsum (q11EdgeS002G026082F03LogY ^ 2) 3 3 = q11EdgeS002G026082F03LogH3 := by
  have hBridge1 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt2 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge6 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge8 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogH3 = N3.frac (391118599905210202706943988759472303370763415505257) (2734292233394836369879225517699555481684417816318099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F03LogH4 = N3.frac (57887858672048384026342964) (520283510315374881397434651) := rfl
  have hInt19 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520283510315374881397434651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2734292233394836369879225517699555481684417816318099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8731083124204627650025 : Int) * (57887858672048384026342964 : Int) * (2734292233394836369879225517699555481684417816318099 : Int) = (505423705947864152768914802392948844418013174100 : Int) * 5255388993084594761590249 * 520283510315374881397434651 := rfl
  have hBridge23 : ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH4) = N3.frac (505423705947864152768914802392948844418013174100) (2734292233394836369879225517699555481684417816318099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2734292233394836369879225517699555481684417816318099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2734292233394836369879225517699555481684417816318099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2734292233394836369879225517699555481684417816318099 + (505423705947864152768914802392948844418013174100 : Int) * 7) * (2734292233394836369879225517699555481684417816318099 : Int) = (391118599905210202706943988759472303370763415505257 : Int) * 7 * 2734292233394836369879225517699555481684417816318099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH4)) = N3.frac (391118599905210202706943988759472303370763415505257) (2734292233394836369879225517699555481684417816318099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2734292233394836369879225517699555481684417816318099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2734292233394836369879225517699555481684417816318099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391118599905210202706943988759472303370763415505257 : Int) * 2734292233394836369879225517699555481684417816318099 = (391118599905210202706943988759472303370763415505257 : Int) * 2734292233394836369879225517699555481684417816318099 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH4)) = q11EdgeS002G026082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 3 2 q11EdgeS002G026082F03LogH4 q11EdgeS002G026082F03LogH3 q11EdgeS002G026082F03LogH4_exact hBridge32
theorem q11EdgeS002G026082F03LogH2_exact : hsum (q11EdgeS002G026082F03LogY ^ 2) 2 4 = q11EdgeS002G026082F03LogH2 := by
  have hBridge1 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt2 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge6 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge8 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogH2 = N3.frac (14386843752295891493303998628543103264283215797889773310038564173482999023776) (71848846536299584404507320914480400067284203199336056986943122082716403083255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F03LogH3 = N3.frac (391118599905210202706943988759472303370763415505257) (2734292233394836369879225517699555481684417816318099) := rfl
  have hInt19 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2734292233394836369879225517699555481684417816318099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14369769307259916880901464182896080013456840639867211397388624416543280616651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8731083124204627650025 : Int) * (391118599905210202706943988759472303370763415505257 : Int) * (14369769307259916880901464182896080013456840639867211397388624416543280616651 : Int) = (3414889007194922480506889129404650165275031604512382529987951387943681425 : Int) * 5255388993084594761590249 * 2734292233394836369879225517699555481684417816318099 := rfl
  have hBridge23 : ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH3) = N3.frac (3414889007194922480506889129404650165275031604512382529987951387943681425) (14369769307259916880901464182896080013456840639867211397388624416543280616651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14369769307259916880901464182896080013456840639867211397388624416543280616651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71848846536299584404507320914480400067284203199336056986943122082716403083255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14369769307259916880901464182896080013456840639867211397388624416543280616651 + (3414889007194922480506889129404650165275031604512382529987951387943681425 : Int) * 5) * (71848846536299584404507320914480400067284203199336056986943122082716403083255 : Int) = (14386843752295891493303998628543103264283215797889773310038564173482999023776 : Int) * 5 * 14369769307259916880901464182896080013456840639867211397388624416543280616651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH3)) = N3.frac (14386843752295891493303998628543103264283215797889773310038564173482999023776) (71848846536299584404507320914480400067284203199336056986943122082716403083255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71848846536299584404507320914480400067284203199336056986943122082716403083255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71848846536299584404507320914480400067284203199336056986943122082716403083255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14386843752295891493303998628543103264283215797889773310038564173482999023776 : Int) * 71848846536299584404507320914480400067284203199336056986943122082716403083255 = (14386843752295891493303998628543103264283215797889773310038564173482999023776 : Int) * 71848846536299584404507320914480400067284203199336056986943122082716403083255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH3)) = q11EdgeS002G026082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 2 3 q11EdgeS002G026082F03LogH3 q11EdgeS002G026082F03LogH2 q11EdgeS002G026082F03LogH3_exact hBridge32
theorem q11EdgeS002G026082F03LogH1_exact : hsum (q11EdgeS002G026082F03LogY ^ 2) 1 5 = q11EdgeS002G026082F03LogH1 := by
  have hBridge1 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt2 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge6 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge8 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogH1 = N3.frac (25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913) (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F03LogH2 = N3.frac (14386843752295891493303998628543103264283215797889773310038564173482999023776) (71848846536299584404507320914480400067284203199336056986943122082716403083255) := rfl
  have hInt19 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71848846536299584404507320914480400067284203199336056986943122082716403083255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8731083124204627650025 : Int) * (14386843752295891493303998628543103264283215797889773310038564173482999023776 : Int) * (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) = (25122545739247888100006172580425803775933419103959355104847093422140315641268818173149730396398880 : Int) * 5255388993084594761590249 * 71848846536299584404507320914480400067284203199336056986943122082716403083255 := rfl
  have hBridge23 : ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH2) = N3.frac (25122545739247888100006172580425803775933419103959355104847093422140315641268818173149730396398880) (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 + (25122545739247888100006172580425803775933419103959355104847093422140315641268818173149730396398880 : Int) * 3) * (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) = (25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913 : Int) * 3 * 75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH2)) = N3.frac (25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913) (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913 : Int) * 75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 = (25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913 : Int) * 75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH2)) = q11EdgeS002G026082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 1 4 q11EdgeS002G026082F03LogH2 q11EdgeS002G026082F03LogH1 q11EdgeS002G026082F03LogH2_exact hBridge32
theorem q11EdgeS002G026082F03LogH0_exact : hsum (q11EdgeS002G026082F03LogY ^ 2) 0 6 = q11EdgeS002G026082F03LogH0 := by
  have hBridge1 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt2 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge6 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge8 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F03LogH0 = N3.frac (397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476) (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F03LogH1 = N3.frac (25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913) (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099) := rfl
  have hInt19 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8731083124204627650025 : Int) * (25198031695918784346312998499792552894344511648563528124787469177706191124838401940041409332432610913 : Int) * (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) = (220006109303409811691880119047416860732812621245559668783633031651238937130796285415593602480445549552637321399802359722825 : Int) * 5255388993084594761590249 * 75518727450538609374638976981636381271705734688378706309047866252852152427591399365604778806108636099 := rfl
  have hBridge23 : ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH1) = N3.frac (220006109303409811691880119047416860732812621245559668783633031651238937130796285415593602480445549552637321399802359722825) (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 + (220006109303409811691880119047416860732812621245559668783633031651238937130796285415593602480445549552637321399802359722825 : Int) * 1) * (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) = (397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476 : Int) * 1 * 396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH1)) = N3.frac (397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476) (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476 : Int) * 396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 = (397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476 : Int) * 396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F03LogY ^ 2) * q11EdgeS002G026082F03LogH1)) = q11EdgeS002G026082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 0 5 q11EdgeS002G026082F03LogH1 q11EdgeS002G026082F03LogH0 q11EdgeS002G026082F03LogH1_exact hBridge32
theorem q11EdgeS002G026082F03LogP0_exact : (q11EdgeS002G026082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F03LogP0 := by
  have hBridge1 : q11EdgeS002G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082F03LogP1_exact : (q11EdgeS002G026082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F03LogP1 := by
  have hBridge1 : q11EdgeS002G026082F03LogP1 = N3.frac (8731083124204627650025) (5255388993084594761590249) := rfl
  have hBridge2 : q11EdgeS002G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt4 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge8 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge10 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8731083124204627650025 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 1 * 5255388993084594761590249 := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogP0 * (q11EdgeS002G026082F03LogY ^ 2)) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8731083124204627650025 : Int) * 5255388993084594761590249 = (8731083124204627650025 : Int) * 5255388993084594761590249 := rfl
  have hBridge19 : (q11EdgeS002G026082F03LogP0 * (q11EdgeS002G026082F03LogY ^ 2)) = q11EdgeS002G026082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 0 q11EdgeS002G026082F03LogP0 q11EdgeS002G026082F03LogP1 q11EdgeS002G026082F03LogP0_exact hBridge19
theorem q11EdgeS002G026082F03LogP2_exact : (q11EdgeS002G026082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F03LogP2 := by
  have hBridge1 : q11EdgeS002G026082F03LogP2 = N3.frac (76231812521770841419715983831354753882500625) (27619113468634710806860863815147025067519371882001) := rfl
  have hBridge2 : q11EdgeS002G026082F03LogP1 = N3.frac (8731083124204627650025) (5255388993084594761590249) := rfl
  have hBridge3 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt4 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge8 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge10 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge9.trans hBridge8
  have hInt11 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27619113468634710806860863815147025067519371882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8731083124204627650025 : Int) * (8731083124204627650025 : Int) * (27619113468634710806860863815147025067519371882001 : Int) = (76231812521770841419715983831354753882500625 : Int) * 5255388993084594761590249 * 5255388993084594761590249 := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogP1 * (q11EdgeS002G026082F03LogY ^ 2)) = N3.frac (76231812521770841419715983831354753882500625) (27619113468634710806860863815147025067519371882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27619113468634710806860863815147025067519371882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27619113468634710806860863815147025067519371882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76231812521770841419715983831354753882500625 : Int) * 27619113468634710806860863815147025067519371882001 = (76231812521770841419715983831354753882500625 : Int) * 27619113468634710806860863815147025067519371882001 := rfl
  have hBridge19 : (q11EdgeS002G026082F03LogP1 * (q11EdgeS002G026082F03LogY ^ 2)) = q11EdgeS002G026082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 1 q11EdgeS002G026082F03LogP1 q11EdgeS002G026082F03LogP2 q11EdgeS002G026082F03LogP1_exact hBridge19
theorem q11EdgeS002G026082F03LogP3_exact : (q11EdgeS002G026082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F03LogP3 := by
  have hBridge1 : q11EdgeS002G026082F03LogP3 = N3.frac (665586291836364412768438763734281770155015705056040847864343765625) (145149184921817342231327921039354343570271117574416276741299236530740208249) := rfl
  have hBridge2 : q11EdgeS002G026082F03LogP2 = N3.frac (76231812521770841419715983831354753882500625) (27619113468634710806860863815147025067519371882001) := rfl
  have hBridge3 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt4 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge8 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge10 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge9.trans hBridge8
  have hInt11 : (27619113468634710806860863815147025067519371882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145149184921817342231327921039354343570271117574416276741299236530740208249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76231812521770841419715983831354753882500625 : Int) * (8731083124204627650025 : Int) * (145149184921817342231327921039354343570271117574416276741299236530740208249 : Int) = (665586291836364412768438763734281770155015705056040847864343765625 : Int) * 27619113468634710806860863815147025067519371882001 * 5255388993084594761590249 := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogP2 * (q11EdgeS002G026082F03LogY ^ 2)) = N3.frac (665586291836364412768438763734281770155015705056040847864343765625) (145149184921817342231327921039354343570271117574416276741299236530740208249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145149184921817342231327921039354343570271117574416276741299236530740208249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145149184921817342231327921039354343570271117574416276741299236530740208249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (665586291836364412768438763734281770155015705056040847864343765625 : Int) * 145149184921817342231327921039354343570271117574416276741299236530740208249 = (665586291836364412768438763734281770155015705056040847864343765625 : Int) * 145149184921817342231327921039354343570271117574416276741299236530740208249 := rfl
  have hBridge19 : (q11EdgeS002G026082F03LogP2 * (q11EdgeS002G026082F03LogY ^ 2)) = q11EdgeS002G026082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 2 q11EdgeS002G026082F03LogP2 q11EdgeS002G026082F03LogP3 q11EdgeS002G026082F03LogP2_exact hBridge19
theorem q11EdgeS002G026082F03LogP4_exact : (q11EdgeS002G026082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F03LogP4 := by
  have hBridge1 : q11EdgeS002G026082F03LogP4 = N3.frac (5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625) (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001) := rfl
  have hBridge2 : q11EdgeS002G026082F03LogP3 = N3.frac (665586291836364412768438763734281770155015705056040847864343765625) (145149184921817342231327921039354343570271117574416276741299236530740208249) := rfl
  have hBridge3 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt4 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge8 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge10 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge9.trans hBridge8
  have hInt11 : (145149184921817342231327921039354343570271117574416276741299236530740208249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (665586291836364412768438763734281770155015705056040847864343765625 : Int) * (8731083124204627650025 : Int) * (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 : Int) = (5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625 : Int) * 145149184921817342231327921039354343570271117574416276741299236530740208249 * 5255388993084594761590249 := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogP3 * (q11EdgeS002G026082F03LogY ^ 2)) = N3.frac (5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625) (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625 : Int) * 762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 = (5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625 : Int) * 762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 := rfl
  have hBridge19 : (q11EdgeS002G026082F03LogP3 * (q11EdgeS002G026082F03LogY ^ 2)) = q11EdgeS002G026082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 3 q11EdgeS002G026082F03LogP3 q11EdgeS002G026082F03LogP4 q11EdgeS002G026082F03LogP3_exact hBridge19
theorem q11EdgeS002G026082F03LogP5_exact : (q11EdgeS002G026082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F03LogP5 := by
  have hBridge1 : q11EdgeS002G026082F03LogP5 = N3.frac (50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625) (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249) := rfl
  have hBridge2 : q11EdgeS002G026082F03LogP4 = N3.frac (5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625) (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001) := rfl
  have hBridge3 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt4 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge8 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge10 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge9.trans hBridge8
  have hInt11 : (762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5811289240354417652624014901492155512372366758527777764735609443011938017248603125390625 : Int) * (8731083124204627650025 : Int) * (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 : Int) = (50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625 : Int) * 762815428793319286612514919006428093653593279680592993020685517705577297248397973389947260667764001 * 5255388993084594761590249 := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogP4 * (q11EdgeS002G026082F03LogY ^ 2)) = N3.frac (50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625) (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625 : Int) * 4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 = (50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625 : Int) * 4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 := rfl
  have hBridge19 : (q11EdgeS002G026082F03LogP4 * (q11EdgeS002G026082F03LogY ^ 2)) = q11EdgeS002G026082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 4 q11EdgeS002G026082F03LogP4 q11EdgeS002G026082F03LogP5 q11EdgeS002G026082F03LogP4_exact hBridge19
theorem q11EdgeS002G026082F03LogP6_exact : (q11EdgeS002G026082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F03LogP6 := by
  have hBridge1 : q11EdgeS002G026082F03LogP6 = N3.frac (443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625) (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001) := rfl
  have hBridge2 : q11EdgeS002G026082F03LogP5 = N3.frac (50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625) (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249) := rfl
  have hBridge3 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hInt4 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge8 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge10 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge9.trans hBridge8
  have hInt11 : (4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50738849416330386206542522705926510356630866257789070749450487722419866828693031695162281419075054003916015625 : Int) * (8731083124204627650025 : Int) * (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 : Int) = (443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625 : Int) * 4008891808235515640134157568872172814419100737407095487370562191385447435633851082204989208879245364491278169730885794826249 * 5255388993084594761590249 := rfl
  have hBridge15 : (q11EdgeS002G026082F03LogP5 * (q11EdgeS002G026082F03LogY ^ 2)) = N3.frac (443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625) (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625 : Int) * 21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 = (443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625 : Int) * 21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 := rfl
  have hBridge19 : (q11EdgeS002G026082F03LogP5 * (q11EdgeS002G026082F03LogY ^ 2)) = q11EdgeS002G026082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03LogY ^ 2) 5 q11EdgeS002G026082F03LogP5 q11EdgeS002G026082F03LogP6 q11EdgeS002G026082F03LogP5_exact hBridge19
def q11EdgeS002G026082F03LogPositive : QI := ⟨((975074568093 : Rat) / 274877906944), ((1950149136187 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082F03LogPositive_exact : logPos q11EdgeS002G026082F03LogArgument q11EdgeS002G026082F03LogK = q11EdgeS002G026082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082F03LogArgument q11EdgeS002G026082F03LogK q11EdgeS002G026082F03LogDown q11EdgeS002G026082F03LogUp q11EdgeS002G026082F03LogY q11EdgeS002G026082F03LogH0 q11EdgeS002G026082F03LogP6 q11EdgeS002G026082F03LogPositive
    q11EdgeS002G026082F03LogDown_exact q11EdgeS002G026082F03LogUp_exact q11EdgeS002G026082F03LogY_exact q11EdgeS002G026082F03LogH0_exact q11EdgeS002G026082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F03LogDown = N3.frac (1192951892781) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082F03LogUp = N3.frac (596475946391) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082F03LogY = N3.frac (93440265005) (2292463520557) := rfl
  have hBridge7 : q11EdgeS002G026082F03LogH0 = N3.frac (397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476) (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651) := rfl
  have hBridge8 : q11EdgeS002G026082F03LogP6 = N3.frac (443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625) (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192951892781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192951892780 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2292463520557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292463520556 rfl
  have hInt15 : (0 : Int) * 2292463520557 ≤ (93440265005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93440265005 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G026082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93440265005 : Int) * (397100295124619458184973479437392525488223785624548012918469289978810535064882053423709525281525736634189176124757496047521476 : Int) * (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 : Int) = (37105156810008151672583438227526875887825847535502075760447933914574247231148423940979985592448512061826473360399959372040646790868747380 : Int) * 2292463520557 * 396880289015316048373281599318345108627490973003302453249685656947159296127751257138293931679045291084636538803357693687798651 := rfl
  have hBridge21 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0) = N3.frac (37105156810008151672583438227526875887825847535502075760447933914574247231148423940979985592448512061826473360399959372040646790868747380) (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (37105156810008151672583438227526875887825847535502075760447933914574247231148423940979985592448512061826473360399959372040646790868747380 : Int) * (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 : Int) = (74210313620016303345166876455053751775651695071004151520895867829148494462296847881959971184897024123652946720799918744081293581737494760 : Int) * 1 * 909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) = N3.frac (74210313620016303345166876455053751775651695071004151520895867829148494462296847881959971184897024123652946720799918744081293581737494760) (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48298276828516228730694691578166993750032992058566877321209747949506502524829844446149260878803948387643727541481928196530320755819176437382809876762847802342557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93440265005 : Int) * (443005111880482056537381828174547240060539923835509388010880629026377814573058019865557412057298875510782804446679113924804931640625 : Int) * (48298276828516228730694691578166993750032992058566877321209747949506502524829844446149260878803948387643727541481928196530320755819176437382809876762847802342557 : Int) = (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125 : Int) * 2292463520557 * 21068285883467926893599186388986572371440602573983145296681159846441131804951092103219815937271931337246867852726146238768439508614364180191887646001 := rfl
  have hBridge31 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) = N3.frac (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125) (48298276828516228730694691578166993750032992058566877321209747949506502524829844446149260878803948387643727541481928196530320755819176437382809876762847802342557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2292463520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93440265005 : Int) * (93440265005 : Int) * (5255388993084594761590249 : Int) = (8731083124204627650025 : Int) * 2292463520557 * 2292463520557 := rfl
  have hBridge36 : (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) = N3.frac (8731083124204627650025) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G026082F03LogY ^ 2) = (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogY) := pow_two q11EdgeS002G026082F03LogY
  have hBridge38 : (q11EdgeS002G026082F03LogY ^ 2) = N3.frac (8731083124204627650025) (5255388993084594761590249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5255388993084594761590249 - (8731083124204627650025 : Int) * 1) * (5255388993084594761590249 : Int) = (5246657909960390133940224 : Int) * 1 * 5255388993084594761590249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2)) = N3.frac (5246657909960390133940224) (5255388993084594761590249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48298276828516228730694691578166993750032992058566877321209747949506502524829844446149260878803948387643727541481928196530320755819176437382809876762847802342557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5255388993084594761590249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48218036094614224779878086076774388123338335360832895974081899487682422985585213641638451794471422237785708072025414223015233378296027132584252626167619473375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5246657909960390133940224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125 : Int) * 5255388993084594761590249 * (48218036094614224779878086076774388123338335360832895974081899487682422985585213641638451794471422237785708072025414223015233378296027132584252626167619473375232 : Int) = (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125 : Int) * 48298276828516228730694691578166993750032992058566877321209747949506502524829844446149260878803948387643727541481928196530320755819176437382809876762847802342557 * (5246657909960390133940224 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))) = N3.frac (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125) (48218036094614224779878086076774388123338335360832895974081899487682422985585213641638451794471422237785708072025414223015233378296027132584252626167619473375232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48218036094614224779878086076774388123338335360832895974081899487682422985585213641638451794471422237785708072025414223015233378296027132584252626167619473375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125 : Int) * (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 : Int) = (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125 : Int) * 1 * 48218036094614224779878086076774388123338335360832895974081899487682422985585213641638451794471422237785708072025414223015233378296027132584252626167619473375232 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2)))) = N3.frac (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125) (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G026082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G026082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G026082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G026082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596475946391 : Int) * 1099511627776 - (1192951892781 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G026082F03LogUp - q11EdgeS002G026082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192951892781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192951892781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192951892781 : Int) = (1 : Int) * 1099511627776 * (1192951892781 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G026082F03LogUp - q11EdgeS002G026082F03LogDown) / q11EdgeS002G026082F03LogDown) = N3.frac (1) (1192951892781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((74210313620016303345166876455053751775651695071004151520895867829148494462296847881959971184897024123652946720799918744081293581737494760 : Int) * 24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 - (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125 : Int) * 909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607) * (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 : Int) = (655481698577609096794650598975780142181895859828909195343478122422572607506085103068968988190011939767918428610711336604515126906128943231658403711984329015585 : Int) * 909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 * 24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) = N3.frac (655481698577609096794650598975780142181895859828909195343478122422572607506085103068968988190011939767918428610711336604515126906128943231658403711984329015585) (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G026082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((655481698577609096794650598975780142181895859828909195343478122422572607506085103068968988190011939767918428610711336604515126906128943231658403711984329015585 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872) * (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 : Int) = (2718669081482303710833472665810806784497334857628649829441681205819214676075164614357771206706294416374531946473239200613580016651866963763768357409380075111623736983233203537 : Int) * 8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) + ((q11EdgeS002G026082F03LogK : Rat) * L2.lo)) = N3.frac (2718669081482303710833472665810806784497334857628649829441681205819214676075164614357771206706294416374531946473239200613580016651866963763768357409380075111623736983233203537) (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((74210313620016303345166876455053751775651695071004151520895867829148494462296847881959971184897024123652946720799918744081293581737494760 : Int) * 24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 + (41394515052681917250000350713501069507148202726572513244902055799645838128959292309478239054675989172216049982494788797332358455430909423828125 : Int) * 909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607) * (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 : Int) = (1966445095732827373172981902291174926546389006488866600326839820412744312322366908498583222488620438260233395184112354245645345707964424359692121997771834703005 : Int) * 909833584595731083147834448068480879119278550244888185564249286478672164921314744566835883637613398184538724799904518404082911906815368607 * 24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) = N3.frac (1966445095732827373172981902291174926546389006488866600326839820412744312322366908498583222488620438260233395184112354245645345707964424359692121997771834703005) (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192951892781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1966445095732827373172981902291174926546389006488866600326839820412744312322366908498583222488620438260233395184112354245645345707964424359692121997771834703005 : Int) * 1192951892781 + (1 : Int) * 24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616) * (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 : Int) = (655481698584345640253648009734315110573006045600800445550310367156657928201782985520805159696588707530813418809099195634342726797737976821548071493973615066847 : Int) * 24109018047307112389939043038387194061669167680416447987040949743841211492792606820819225897235711118892854036012707111507616689148013566292126313083809736687616 * 1192951892781 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) + ((q11EdgeS002G026082F03LogUp - q11EdgeS002G026082F03LogDown) / q11EdgeS002G026082F03LogDown)) = N3.frac (655481698584345640253648009734315110573006045600800445550310367156657928201782985520805159696588707530813418809099195634342726797737976821548071493973615066847) (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G026082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((655481698584345640253648009734315110573006045600800445550310367156657928201782985520805159696588707530813418809099195634342726797737976821548071493973615066847 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872) * (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 : Int) = (2718669081482946157685124726081502167795669162835826346957780581626796838360724535497638180964198893093205051715693161435493006899430981896525133799192160771453405395931919023 : Int) * 8036339349102370796646347679462398020556389226805482662346983247947070497597535606939741965745237039630951345337569037169205563049337855430708771027936578895872 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) + ((q11EdgeS002G026082F03LogUp - q11EdgeS002G026082F03LogDown) / q11EdgeS002G026082F03LogDown)) + ((q11EdgeS002G026082F03LogK : Rat) * L2.hi)) = N3.frac (2718669081482946157685124726081502167795669162835826346957780581626796838360724535497638180964198893093205051715693161435493006899430981896525133799192160771453405395931919023) (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900298272372 : Int) * 766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 ≤ (2718669081482303710833472665810806784497334857628649829441681205819214676075164614357771206706294416374531946473239200613580016651866963763768357409380075111623736983233203537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746034439308629298469392519746903409727557387952307113479716109332831070701374395917855040446246050503790639984396304624067436370024954608525697841964390474831240377990643712 rfl
  have hInt114 : (2718669081482303710833472665810806784497334857628649829441681205819214676075164614357771206706294416374531946473239200613580016651866963763768357409380075111623736983233203537 : Int) * 1099511627776 < ((3900298272372 : Int)+1) * 766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20370604207755855934899365577803432747989375163144953165618444189953209846486284370435170825539403257400856420019687842783374925421236743432459795434956725168759622009356287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) + ((q11EdgeS002G026082F03LogK : Rat) * L2.lo))) = N3.frac (3900298272372) 1099511627776 := root129_rdn_cert (3900298272372 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900298272374 : Int)-1) * 766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 < (2718669081482946157685124726081502167795669162835826346957780581626796838360724535497638180964198893093205051715693161435493006899430981896525133799192160771453405395931919023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686007179411767327081440716221992315016656315926256027206599373267832222234843950042005660840221756705712747620063069495943420989162037913298546801430774619526053454149582847 rfl
  have hInt118 : (2718669081482946157685124726081502167795669162835826346957780581626796838360724535497638180964198893093205051715693161435493006899430981896525133799192160771453405395931919023 : Int) * 1099511627776 ≤ (3900298272374 : Int) * 766405043516385154404291885324706842475546763115452066645334553522784280547860680288290211271785453761191496404415992466850811295446191351958157637399347200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80397864104617827322851169102714527458890447189196039438735180254952058313016730246284550431563697055478748784352922970907390306284153438659610835968572580473946545850417152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) + ((q11EdgeS002G026082F03LogUp - q11EdgeS002G026082F03LogDown) / q11EdgeS002G026082F03LogDown)) + ((q11EdgeS002G026082F03LogK : Rat) * L2.hi))) = N3.frac (3900298272374) 1099511627776 := root129_rup_cert (3900298272374 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G026082F03LogPositive.lo = N3.frac (975074568093) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G026082F03LogPositive.hi = N3.frac (1950149136187) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900298272372 : Int) * 274877906944 = (975074568093 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) + ((q11EdgeS002G026082F03LogK : Rat) * L2.lo))) = q11EdgeS002G026082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900298272374 : Int) * 549755813888 = (1950149136187 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F03LogY * q11EdgeS002G026082F03LogP6) / ((1 : Rat) - (q11EdgeS002G026082F03LogY ^ 2))))) + ((q11EdgeS002G026082F03LogUp - q11EdgeS002G026082F03LogDown) / q11EdgeS002G026082F03LogDown)) + ((q11EdgeS002G026082F03LogK : Rat) * L2.hi))) = q11EdgeS002G026082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G026082F03LogValue : QI := ⟨((975074568093 : Rat) / 274877906944), ((1950149136187 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082F03LogValue_exact : logI q11EdgeS002G026082F03LogArgument = q11EdgeS002G026082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082F03LogArgument q11EdgeS002G026082F03LogK q11EdgeS002G026082F03LogPositive q11EdgeS002G026082F03LogValue q11EdgeS002G026082F03LogK_exact q11EdgeS002G026082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F03LogArgument = N3.frac (879660478393869407948033070065144649834944041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (879660478393869407948033070065144649834944041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879660478393869407948033070065144649834944040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F03LogPositive.lo = N3.frac (975074568093) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G026082F03LogPositive.hi = N3.frac (1950149136187) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G026082F03LogValue.lo = N3.frac (975074568093) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G026082F03LogValue.hi = N3.frac (1950149136187) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975074568093 : Int) * 274877906944 = (975074568093 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G026082F03LogPositive.lo = q11EdgeS002G026082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1950149136187 : Int) * 549755813888 = (1950149136187 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G026082F03LogPositive.hi = q11EdgeS002G026082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082F03AtanMagnitude : Rat := ((29644254253087787220429 : Rat) / 937373016550000000000)
def q11EdgeS002G026082F03AtanReduced : Rat := ((937373016550000000000 : Rat) / 29644254253087787220429)
def q11EdgeS002G026082F03AtanRatio : Rat := ((937373016550000000000 : Rat) / 29644254253087787220429)
def q11EdgeS002G026082F03AtanDown : Rat := ((34767362419 : Rat) / 1099511627776)
def q11EdgeS002G026082F03AtanUp : Rat := ((8691840605 : Rat) / 274877906944)
def q11EdgeS002G026082F03AtanIndex : Nat := 0
theorem q11EdgeS002G026082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082F03AtanArgument = q11EdgeS002G026082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082F03AtanArgument = N3.frac (29644254253087787220429) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (29644254253087787220429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29644254253087787220429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082F03AtanMagnitude = N3.frac (29644254253087787220429) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29644254253087787220429 : Int) * 937373016550000000000 = (29644254253087787220429 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082F03AtanArgument = q11EdgeS002G026082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082F03AtanMagnitude = q11EdgeS002G026082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G026082F03AtanMagnitude = N3.frac (29644254253087787220429) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (29644254253087787220429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28706881236537787220428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (29644254253087787220429 : Int) = (937373016550000000000 : Int) * 1 * (29644254253087787220429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082F03AtanMagnitude) = N3.frac (937373016550000000000) (29644254253087787220429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082F03AtanReduced = N3.frac (937373016550000000000) (29644254253087787220429) := rfl
  have hInt14 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 29644254253087787220429 = (937373016550000000000 : Int) * 29644254253087787220429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082F03AtanMagnitude) = q11EdgeS002G026082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082F03AtanIndex_exact : atIdx q11EdgeS002G026082F03AtanReduced = q11EdgeS002G026082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G026082F03AtanReduced = N3.frac (937373016550000000000) (29644254253087787220429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29644254253087787220429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29644254253087787220428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 29644254253087787220429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22145270120687787220428 rfl
  have hBridge13 : q11EdgeS002G026082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082F03AtanIndex]
theorem q11EdgeS002G026082F03AtanRatio_exact : (q11EdgeS002G026082F03AtanReduced - (q11EdgeS002G026082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082F03AtanReduced * ((q11EdgeS002G026082F03AtanIndex : Rat) / 4)) = q11EdgeS002G026082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G026082F03AtanReduced = N3.frac (937373016550000000000) (29644254253087787220429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 29644254253087787220429) * (29644254253087787220429 : Int) = (937373016550000000000 : Int) * 29644254253087787220429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082F03AtanReduced - ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (29644254253087787220429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29644254253087787220429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082F03AtanReduced * ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082F03AtanReduced * ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (29644254253087787220429 : Int) = (937373016550000000000 : Int) * 29644254253087787220429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F03AtanReduced - ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F03AtanReduced * ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (29644254253087787220429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082F03AtanRatio = N3.frac (937373016550000000000) (29644254253087787220429) := rfl
  have hInt35 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29644254253087787220429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 29644254253087787220429 = (937373016550000000000 : Int) * 29644254253087787220429 := rfl
  have hBridge38 : ((q11EdgeS002G026082F03AtanReduced - ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F03AtanReduced * ((q11EdgeS002G026082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082F03AtanDown_exact : rdn q11EdgeS002G026082F03AtanRatio = q11EdgeS002G026082F03AtanDown := by
  have hBridge1 : q11EdgeS002G026082F03AtanRatio = N3.frac (937373016550000000000) (29644254253087787220429) := rfl
  have hInt2 : 0 < (29644254253087787220429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34767362419 : Int) * 29644254253087787220429 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2104639577388316342249 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((34767362419 : Int)+1) * 29644254253087787220429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27539614675699470878179 rfl
  have hBridge5 : (rdn q11EdgeS002G026082F03AtanRatio) = N3.frac (34767362419) 1099511627776 := root129_rdn_cert (34767362419 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34767362419 : Int) * 1099511627776 = (34767362419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082F03AtanRatio) = q11EdgeS002G026082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082F03AtanUp_exact : rup q11EdgeS002G026082F03AtanRatio = q11EdgeS002G026082F03AtanUp := by
  have hBridge1 : q11EdgeS002G026082F03AtanRatio = N3.frac (937373016550000000000) (29644254253087787220429) := rfl
  have hInt2 : 0 < (29644254253087787220429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34767362420 : Int)-1) * 29644254253087787220429 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104639577388316342248 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (34767362420 : Int) * 29644254253087787220429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27539614675699470878180 rfl
  have hBridge5 : (rup q11EdgeS002G026082F03AtanRatio) = N3.frac (34767362420) 1099511627776 := root129_rup_cert (34767362420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F03AtanUp = N3.frac (8691840605) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34767362420 : Int) * 274877906944 = (8691840605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082F03AtanRatio) = q11EdgeS002G026082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082F03AtanH0 : Rat := ((8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G026082F03AtanH1 : Rat := ((2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G026082F03AtanH2 : Rat := ((1223551219194140474278706635015281297098384360502793913648924104072465772893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G026082F03AtanH3 : Rat := ((144576233072816205306409167430614727382888680051375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G026082F03AtanH4 : Rat := ((13287305090354754079983887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F03AtanP1 : Rat := ((1208769489574093531561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082F03AtanP2 : Rat := ((1461123678925214610895974067638180903096721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082F03AtanP3 : Rat := ((1766161723579053387309637530675361590013259517766153880049111481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082F03AtanP4 : Rat := ((2134882405115953635279351086415628004646801015135944592453498882545960399247480951841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082F03AtanP5 : Rat := ((2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082F03AtanP6 : Rat := ((3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082F03AtanH6_exact : hsum (-q11EdgeS002G026082F03AtanDown ^ 2) 6 0 = q11EdgeS002G026082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge8 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (-1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082F03AtanH5_exact : hsum (-q11EdgeS002G026082F03AtanDown ^ 2) 5 1 = q11EdgeS002G026082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge8 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (-1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1208769489574093531561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH6)) = q11EdgeS002G026082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F03AtanDown ^ 2) 5 0 q11EdgeS002G026082F03AtanH6 q11EdgeS002G026082F03AtanH5 q11EdgeS002G026082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_481c30a90fbe7737 : q11EdgeS002G026082F03AtanH4 = N3.frac (13287305090354754079983887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanH4_exact : hsum (-q11EdgeS002G026082F03AtanDown ^ 2) 4 2 = q11EdgeS002G026082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge8 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (-1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F03AtanH4 = N3.frac (13287305090354754079983887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_481c30a90fbe7737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1208769489574093531561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1208769489574093531561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH5) = N3.frac (-1208769489574093531561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1208769489574093531561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287305090354754079983887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH5)) = N3.frac (13287305090354754079983887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287305090354754079983887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287305090354754079983887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH5)) = q11EdgeS002G026082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F03AtanDown ^ 2) 4 1 q11EdgeS002G026082F03AtanH5 q11EdgeS002G026082F03AtanH4 q11EdgeS002G026082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e82935f8200db35 : q11EdgeS002G026082F03AtanH3 = N3.frac (144576233072816205306409167430614727382888680051375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanH3_exact : hsum (-q11EdgeS002G026082F03AtanDown ^ 2) 3 3 = q11EdgeS002G026082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge8 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (-1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F03AtanH3 = N3.frac (144576233072816205306409167430614727382888680051375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e82935f8200db35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F03AtanH4 = N3.frac (13287305090354754079983887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_481c30a90fbe7737
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1208769489574093531561 : Int) * (13287305090354754079983887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16061288991883370822233001185327366149805957607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH4) = N3.frac (-16061288991883370822233001185327366149805957607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16061288991883370822233001185327366149805957607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144576233072816205306409167430614727382888680051375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH4)) = N3.frac (144576233072816205306409167430614727382888680051375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144576233072816205306409167430614727382888680051375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144576233072816205306409167430614727382888680051375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH4)) = q11EdgeS002G026082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F03AtanDown ^ 2) 3 2 q11EdgeS002G026082F03AtanH4 q11EdgeS002G026082F03AtanH3 q11EdgeS002G026082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e464d74142e9c94 : q11EdgeS002G026082F03AtanH2 = N3.frac (1223551219194140474278706635015281297098384360502793913648924104072465772893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanH2_exact : hsum (-q11EdgeS002G026082F03AtanDown ^ 2) 2 4 = q11EdgeS002G026082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge8 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (-1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F03AtanH2 = N3.frac (1223551219194140474278706635015281297098384360502793913648924104072465772893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e464d74142e9c94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F03AtanH3 = N3.frac (144576233072816205306409167430614727382888680051375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e82935f8200db35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1208769489574093531561 : Int) * (144576233072816205306409167430614727382888680051375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-174759339455973224503706599912246874012396006402004865869798684663946375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH3) = N3.frac (-174759339455973224503706599912246874012396006402004865869798684663946375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-174759339455973224503706599912246874012396006402004865869798684663946375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223551219194140474278706635015281297098384360502793913648924104072465772893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH3)) = N3.frac (1223551219194140474278706635015281297098384360502793913648924104072465772893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223551219194140474278706635015281297098384360502793913648924104072465772893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223551219194140474278706635015281297098384360502793913648924104072465772893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH3)) = q11EdgeS002G026082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F03AtanDown ^ 2) 2 3 q11EdgeS002G026082F03AtanH3 q11EdgeS002G026082F03AtanH2 q11EdgeS002G026082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5781a901fd14b796 : q11EdgeS002G026082F03AtanH1 = N3.frac (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanH1_exact : hsum (-q11EdgeS002G026082F03AtanDown ^ 2) 1 5 = q11EdgeS002G026082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge8 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (-1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F03AtanH1 = N3.frac (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5781a901fd14b796
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F03AtanH2 = N3.frac (1223551219194140474278706635015281297098384360502793913648924104072465772893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e464d74142e9c94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1208769489574093531561 : Int) * (1223551219194140474278706635015281297098384360502793913648924104072465772893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1478991382693061013361021176144921256964276747223598321662139634173544590084881439498439753775973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH2) = N3.frac (-1478991382693061013361021176144921256964276747223598321662139634173544590084881439498439753775973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1478991382693061013361021176144921256964276747223598321662139634173544590084881439498439753775973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH2)) = N3.frac (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH2)) = q11EdgeS002G026082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F03AtanDown ^ 2) 1 4 q11EdgeS002G026082F03AtanH2 q11EdgeS002G026082F03AtanH1 q11EdgeS002G026082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c8ef94eba61a9411 : q11EdgeS002G026082F03AtanH0 = N3.frac (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanH0_exact : hsum (-q11EdgeS002G026082F03AtanDown ^ 2) 0 6 = q11EdgeS002G026082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge8 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (-1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F03AtanH0 = N3.frac (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8ef94eba61a9411
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F03AtanH1 = N3.frac (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5781a901fd14b796
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1208769489574093531561 : Int) * (2465586035105958084152889049449687771109159446574710350967170917400490238686554953837022770657969307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2980325173156042008498369895540764521752743243560487403979917615819256718110174729640268763346593483037080690084373798227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH1) = N3.frac (-2980325173156042008498369895540764521752743243560487403979917615819256718110174729640268763346593483037080690084373798227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2980325173156042008498369895540764521752743243560487403979917615819256718110174729640268763346593483037080690084373798227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH1)) = N3.frac (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F03AtanDown ^ 2)) * q11EdgeS002G026082F03AtanH1)) = q11EdgeS002G026082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F03AtanDown ^ 2) 0 5 q11EdgeS002G026082F03AtanH1 q11EdgeS002G026082F03AtanH0 q11EdgeS002G026082F03AtanH1_exact hBridge33
theorem q11EdgeS002G026082F03AtanP0_exact : (q11EdgeS002G026082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a55dd852ff75f456 : q11EdgeS002G026082F03AtanP1 = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanP1_exact : (q11EdgeS002G026082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G026082F03AtanP1 = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a55dd852ff75f456
  have hBridge2 : q11EdgeS002G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge10 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1208769489574093531561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03AtanP0 * (q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1208769489574093531561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1208769489574093531561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F03AtanP0 * (q11EdgeS002G026082F03AtanDown ^ 2)) = q11EdgeS002G026082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03AtanDown ^ 2) 0 q11EdgeS002G026082F03AtanP0 q11EdgeS002G026082F03AtanP1 q11EdgeS002G026082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53608280fe08b64d : q11EdgeS002G026082F03AtanP2 = N3.frac (1461123678925214610895974067638180903096721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanP2_exact : (q11EdgeS002G026082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G026082F03AtanP2 = N3.frac (1461123678925214610895974067638180903096721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53608280fe08b64d
  have hBridge2 : q11EdgeS002G026082F03AtanP1 = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a55dd852ff75f456
  have hBridge3 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge10 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1208769489574093531561 : Int) * (1208769489574093531561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1461123678925214610895974067638180903096721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03AtanP1 * (q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (1461123678925214610895974067638180903096721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1461123678925214610895974067638180903096721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1461123678925214610895974067638180903096721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F03AtanP1 * (q11EdgeS002G026082F03AtanDown ^ 2)) = q11EdgeS002G026082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03AtanDown ^ 2) 1 q11EdgeS002G026082F03AtanP1 q11EdgeS002G026082F03AtanP2 q11EdgeS002G026082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7b43b6fc0fb43a5 : q11EdgeS002G026082F03AtanP3 = N3.frac (1766161723579053387309637530675361590013259517766153880049111481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanP3_exact : (q11EdgeS002G026082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G026082F03AtanP3 = N3.frac (1766161723579053387309637530675361590013259517766153880049111481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7b43b6fc0fb43a5
  have hBridge2 : q11EdgeS002G026082F03AtanP2 = N3.frac (1461123678925214610895974067638180903096721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53608280fe08b64d
  have hBridge3 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge10 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1461123678925214610895974067638180903096721 : Int) * (1208769489574093531561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1766161723579053387309637530675361590013259517766153880049111481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03AtanP2 * (q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (1766161723579053387309637530675361590013259517766153880049111481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1766161723579053387309637530675361590013259517766153880049111481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1766161723579053387309637530675361590013259517766153880049111481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F03AtanP2 * (q11EdgeS002G026082F03AtanDown ^ 2)) = q11EdgeS002G026082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03AtanDown ^ 2) 2 q11EdgeS002G026082F03AtanP2 q11EdgeS002G026082F03AtanP3 q11EdgeS002G026082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5baead54ce2e35e : q11EdgeS002G026082F03AtanP4 = N3.frac (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanP4_exact : (q11EdgeS002G026082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G026082F03AtanP4 = N3.frac (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5baead54ce2e35e
  have hBridge2 : q11EdgeS002G026082F03AtanP3 = N3.frac (1766161723579053387309637530675361590013259517766153880049111481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7b43b6fc0fb43a5
  have hBridge3 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge10 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1766161723579053387309637530675361590013259517766153880049111481 : Int) * (1208769489574093531561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03AtanP3 * (q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F03AtanP3 * (q11EdgeS002G026082F03AtanDown ^ 2)) = q11EdgeS002G026082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03AtanDown ^ 2) 3 q11EdgeS002G026082F03AtanP3 q11EdgeS002G026082F03AtanP4 q11EdgeS002G026082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a36086bd61b7c09 : q11EdgeS002G026082F03AtanP5 = N3.frac (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanP5_exact : (q11EdgeS002G026082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G026082F03AtanP5 = N3.frac (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a36086bd61b7c09
  have hBridge2 : q11EdgeS002G026082F03AtanP4 = N3.frac (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5baead54ce2e35e
  have hBridge3 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge10 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2134882405115953635279351086415628004646801015135944592453498882545960399247480951841 : Int) * (1208769489574093531561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03AtanP4 * (q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F03AtanP4 * (q11EdgeS002G026082F03AtanDown ^ 2)) = q11EdgeS002G026082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03AtanDown ^ 2) 4 q11EdgeS002G026082F03AtanP4 q11EdgeS002G026082F03AtanP5 q11EdgeS002G026082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5eb947c825d454c8 : q11EdgeS002G026082F03AtanP6 = N3.frac (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanP6_exact : (q11EdgeS002G026082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G026082F03AtanP6 = N3.frac (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5eb947c825d454c8
  have hBridge2 : q11EdgeS002G026082F03AtanP5 = N3.frac (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a36086bd61b7c09
  have hBridge3 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34767362419 : Int) * (34767362419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1208769489574093531561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F03AtanDown ^ 2) = (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanDown) := pow_two q11EdgeS002G026082F03AtanDown
  have hBridge10 : (q11EdgeS002G026082F03AtanDown ^ 2) = N3.frac (1208769489574093531561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2580580715132724440884772901158072330771753262799890723792963346110401613964391083192519045724477454553801 : Int) * (1208769489574093531561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F03AtanP5 * (q11EdgeS002G026082F03AtanDown ^ 2)) = N3.frac (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F03AtanP5 * (q11EdgeS002G026082F03AtanDown ^ 2)) = q11EdgeS002G026082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F03AtanDown ^ 2) 5 q11EdgeS002G026082F03AtanP5 q11EdgeS002G026082F03AtanP6 q11EdgeS002G026082F03AtanP5_exact hBridge19
def q11EdgeS002G026082F03AtanSeries : QI := ⟨((4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Rat) / (45045 * 2 ^ 520)), ((4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082F03AtanShifted : QI := ⟨((4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Rat) / (45045 * 2 ^ 520)), ((4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082F03AtanPositive : QI := ⟨((4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G026082F03AtanValue : QI := ⟨((846176522217 : Rat) / 549755813888), ((423088261109 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_00d9ed91fe20c005 : q11EdgeS002G026082F03AtanSeries.lo = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ffe9c9428bbd8c6 : q11EdgeS002G026082F03AtanSeries.hi = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanSeries_exact : atser q11EdgeS002G026082F03AtanRatio = q11EdgeS002G026082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082F03AtanRatio q11EdgeS002G026082F03AtanDown q11EdgeS002G026082F03AtanUp q11EdgeS002G026082F03AtanH0 q11EdgeS002G026082F03AtanP6 q11EdgeS002G026082F03AtanSeries
    q11EdgeS002G026082F03AtanDown_exact q11EdgeS002G026082F03AtanUp_exact q11EdgeS002G026082F03AtanH0_exact q11EdgeS002G026082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F03AtanDown = N3.frac (34767362419) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082F03AtanUp = N3.frac (8691840605) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G026082F03AtanH0 = N3.frac (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8ef94eba61a9411
  have hBridge7 : q11EdgeS002G026082F03AtanP6 = N3.frac (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5eb947c825d454c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34767362419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34767362419 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34767362419 : Int) * (8944515502397982221149261561094895380030677828909698984554254752797524753570244564662080880352330992442367410195485690749613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (310977212134234511457014983388811938128415311415931580220194058158964797233500356954071446233900068025689737720620886648020350954993847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanH0) = N3.frac (310977212134234511457014983388811938128415311415931580220194058158964797233500356954071446233900068025689737720620886648020350954993847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34767362419 : Int) * (3119327233835732585814854336720889049787320498184540982719574238140787032866460289383629226172075656948737657443804497566013361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (108450780442223674323393059158469009641844306631289567889369853782816555517563889310672255431845074422624277840901824093059789898883280259 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanP6) = N3.frac (108450780442223674323393059158469009641844306631289567889369853782816555517563889310672255431845074422624277840901824093059789898883280259) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (108450780442223674323393059158469009641844306631289567889369853782816555517563889310672255431845074422624277840901824093059789898883280259 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (108450780442223674323393059158469009641844306631289567889369853782816555517563889310672255431845074422624277840901824093059789898883280259 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanP6) / (13 : Rat)) = N3.frac (108450780442223674323393059158469009641844306631289567889369853782816555517563889310672255431845074422624277840901824093059789898883280259) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((310977212134234511457014983388811938128415311415931580220194058158964797233500356954071446233900068025689737720620886648020350954993847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (108450780442223674323393059158469009641844306631289567889369853782816555517563889310672255431845074422624277840901824093059789898883280259 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanH0) - ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanP6) / (13 : Rat))) = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((310977212134234511457014983388811938128415311415931580220194058158964797233500356954071446233900068025689737720620886648020350954993847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (108450780442223674323393059158469009641844306631289567889369853782816555517563889310672255431845074422624277840901824093059789898883280259 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4887328953791074205696255063901896311547147246493682560918482360855523950510352427866066699934331926494579168773674977684374649487686792398851364264550033785371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanH0) + ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanP6) / (13 : Rat))) = N3.frac (4887328953791074205696255063901896311547147246493682560918482360855523950510352427866066699934331926494579168773674977684374649487686792398851364264550033785371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8691840605 : Int) * 1099511627776 - (34767362419 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082F03AtanUp - q11EdgeS002G026082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4887328953791074205696255063901896311547147246493682560918482360855523950510352427866066699934331926494579168773674977684374649487686792398851364264550033785371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanH0) + ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F03AtanUp - q11EdgeS002G026082F03AtanDown)) = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082F03AtanSeries.lo = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00d9ed91fe20c005
  have hBridge52 : q11EdgeS002G026082F03AtanSeries.hi = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ffe9c9428bbd8c6
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanH0) - ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanP6) / (13 : Rat))) = q11EdgeS002G026082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanH0) + ((q11EdgeS002G026082F03AtanDown * q11EdgeS002G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F03AtanUp - q11EdgeS002G026082F03AtanDown)) = q11EdgeS002G026082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a368f5dd5d477cac : q11EdgeS002G026082F03AtanShifted.lo = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7df62807993929bd : q11EdgeS002G026082F03AtanShifted.hi = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanShifted_exact : atanS q11EdgeS002G026082F03AtanReduced = q11EdgeS002G026082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082F03AtanReduced q11EdgeS002G026082F03AtanRatio q11EdgeS002G026082F03AtanIndex q11EdgeS002G026082F03AtanSeries q11EdgeS002G026082F03AtanShifted
    q11EdgeS002G026082F03AtanIndex_exact q11EdgeS002G026082F03AtanRatio_exact q11EdgeS002G026082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F03AtanSeries.lo = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00d9ed91fe20c005
  have hBridge5 : q11EdgeS002G026082F03AtanSeries.hi = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ffe9c9428bbd8c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082F03AtanSeries.lo) = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082F03AtanSeries.hi) = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082F03AtanShifted.lo = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a368f5dd5d477cac
  have hBridge17 : q11EdgeS002G026082F03AtanShifted.hi = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7df62807993929bd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082F03AtanSeries.lo) = q11EdgeS002G026082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082F03AtanSeries.hi) = q11EdgeS002G026082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6549e322806f0a5b : q11EdgeS002G026082F03AtanPositive.lo = N3.frac (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38384d282ca3e9ae : q11EdgeS002G026082F03AtanPositive.hi = N3.frac (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F03AtanPositive_exact : atanP q11EdgeS002G026082F03AtanMagnitude = q11EdgeS002G026082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082F03AtanMagnitude q11EdgeS002G026082F03AtanReduced q11EdgeS002G026082F03AtanShifted q11EdgeS002G026082F03AtanPositive
    q11EdgeS002G026082F03AtanReduced_exact q11EdgeS002G026082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F03AtanMagnitude = N3.frac (29644254253087787220429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (29644254253087787220429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28706881236537787220428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082F03AtanShifted.lo = N3.frac (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a368f5dd5d477cac
  have hBridge24 : q11EdgeS002G026082F03AtanShifted.hi = N3.frac (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7df62807993929bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4887328953931693369145238933964480358763180422736128164254825986345974675756677297841203042292651114907074164614569381796738410816012246463324905076171874763291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F03AtanShifted.hi) = N3.frac (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4887328953791074204944691155437286248486033346525492324100501315900687245037019341151147970197614173571620438630988611935588404050237151433947020265288901590501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F03AtanShifted.lo) = N3.frac (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082F03AtanPositive.lo = N3.frac (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6549e322806f0a5b
  have hBridge46 : q11EdgeS002G026082F03AtanPositive.hi = N3.frac (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38384d282ca3e9ae
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F03AtanShifted.hi) = q11EdgeS002G026082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F03AtanShifted.lo) = q11EdgeS002G026082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082F03AtanValue_exact : atanI q11EdgeS002G026082F03AtanArgument = q11EdgeS002G026082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082F03AtanArgument q11EdgeS002G026082F03AtanMagnitude q11EdgeS002G026082F03AtanPositive q11EdgeS002G026082F03AtanValue
    q11EdgeS002G026082F03AtanMagnitude_exact q11EdgeS002G026082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F03AtanArgument = N3.frac (29644254253087787220429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (29644254253087787220429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29644254253087787220429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F03AtanPositive.lo = N3.frac (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6549e322806f0a5b
  have hBridge10 : q11EdgeS002G026082F03AtanPositive.hi = N3.frac (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38384d282ca3e9ae
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692353044434 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 841771125089955559379089580506306584345371636382410377077018647349963599206899627693610110865628007761503110285569027909868454615662982606761000517866502080112748749737951232 rfl
  have hInt13 : (4539056193708233774553072292048671725558646945958685113132144287555402514932767866192169434735506433101994747740949224118161519765530169873669958934522811163686703337298343057 : Int) * 1099511627776 < ((1692353044434 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2107226473563678651315793017365677491886601182897786691768478546167843337974071678800727915310779047415730703444949840062335371806525167994982669987402336319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G026082F03AtanPositive.lo) = N3.frac (1692353044434) 1099511627776 := root129_rdn_cert (1692353044434 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692353044436 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 841771157063678847038691295289774526103476778238276756481062491959960675374569972449554890126210492567434176139009743385208246769967038431725077924537689785878453218101428223 rfl
  have hInt17 : (4539056193710915872273668792541314173923010547260778413643200786143634086342662656326362608217169287935695032193722677276225995542819526737742439797798359406715982908086405999 : Int) * 1099511627776 ≤ (1692353044436 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2107226441589955363656191302582209550128496041041920312364434701557846261806401334044783136050196562609799637591509124586995579652221112170018592580731148614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G026082F03AtanPositive.hi) = N3.frac (1692353044436) 1099511627776 := root129_rup_cert (1692353044436 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082F03AtanValue.lo = N3.frac (846176522217) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G026082F03AtanValue.hi = N3.frac (423088261109) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692353044434 : Int) * 549755813888 = (846176522217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082F03AtanPositive.lo) = q11EdgeS002G026082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692353044436 : Int) * 274877906944 = (423088261109 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082F03AtanPositive.hi) = q11EdgeS002G026082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082F03 : EV := ⟨⟨((5324887951391 : Rat) / 1099511627776), ((2662443975699 : Rat) / 549755813888)⟩, ⟨((975074568093 : Rat) / 549755813888), ((1950149136187 : Rat) / 1099511627776)⟩, ⟨((846176522217 : Rat) / 549755813888), ((423088261109 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G026082F03AtU_exact : edge q11EdgeS002G026082F03U q11EdgeS002G026082Y = q11EdgeS002G026082F03 := by
  refine q11Edge082_exact q11EdgeS002G026082F03U q11EdgeS002G026082Y q11EdgeS002G026082F03LogArgument q11EdgeS002G026082F03AtanArgument q11EdgeS002G026082F03LogValue q11EdgeS002G026082F03AtanValue q11EdgeS002G026082F03
    q11EdgeS002G026082F03LogArgument_exact q11EdgeS002G026082F03AtanArgument_exact q11EdgeS002G026082F03LogValue_exact q11EdgeS002G026082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F03U = N3.frac (29644254253087787220429) (5033510732905781605000) := rfl
  have hBridge5 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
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
  have hInt17 : 0 < (5033510732905781605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5033510732905781604999 rfl
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (29644254253087787220429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29644254253087787220429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082F03LogValue.lo = N3.frac (975074568093) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G026082F03LogValue.hi = N3.frac (1950149136187) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975074568093 : Int) * (549755813888 : Int) = (975074568093 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.lo) = N3.frac (975074568093) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1950149136187 : Int) * (1099511627776 : Int) = (1950149136187 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.hi) = N3.frac (1950149136187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082F03AtanValue.lo = N3.frac (846176522217) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G026082F03AtanValue.hi = N3.frac (423088261109) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975074568093 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425318754205 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.lo) - (1 : Rat)) = N3.frac (425318754205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (553440357936520269895510786048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29644254253087787220429 : Int) * (425318754205 : Int) * (553440357936520269895510786048000 : Int) = (2521651457651914087018596401130789 : Int) * 5033510732905781605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.lo) - (1 : Rat))) = N3.frac (2521651457651914087018596401130789) (553440357936520269895510786048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (846176522217 : Int) * (4323752796379064608558678016 : Int) = (1239348498694277162017734375 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.lo) = N3.frac (1239348498694277162017734375) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (553440357936520269895510786048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (32555315172736486464441810944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2521651457651914087018596401130789 : Int) * 4323752796379064608558678016 + (1239348498694277162017734375 : Int) * 553440357936520269895510786048000) * (32555315172736486464441810944000 : Int) = (157664003852045974338639200066517 : Int) * 553440357936520269895510786048000 * 4323752796379064608558678016 := rfl
  have hBridge57 : ((q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.lo)) = N3.frac (157664003852045974338639200066517) (32555315172736486464441810944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1950149136187 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850637508411 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.hi) - (1 : Rat)) = N3.frac (850637508411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29644254253087787220429 : Int) * (850637508411 : Int) * (5534403579365202698955107860480000 : Int) = (25216514576548785124439051798528319 : Int) * 5033510732905781605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.hi) - (1 : Rat))) = N3.frac (25216514576548785124439051798528319) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (423088261109 : Int) * (2161876398189532304279339008 : Int) = (619674249347870903678046875 : Int) * 1006702146581156321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.hi) = N3.frac (619674249347870903678046875) (2161876398189532304279339008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25216514576548785124439051798528319 : Int) * 2161876398189532304279339008 + (619674249347870903678046875 : Int) * 5534403579365202698955107860480000) * (5534403579365202698955107860480000 : Int) = (26802880654879334637854851798528319 : Int) * 5534403579365202698955107860480000 * 2161876398189532304279339008 := rfl
  have hBridge77 : ((q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.hi)) = N3.frac (26802880654879334637854851798528319) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (32555315172736486464441810944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5324887951391 : Int) * 32555315172736486464441810944000 ≤ (157664003852045974338639200066517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3474807944356673976350321672192 rfl
  have hInt80 : (157664003852045974338639200066517 : Int) * 1099511627776 < ((5324887951391 : Int)+1) * 32555315172736486464441810944000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29080507228379812488091489271807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.lo))) = N3.frac (5324887951391) 1099511627776 := root129_rdn_cert (5324887951391 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5534403579365202698955107860480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5324887951398 : Int)-1) * 5534403579365202698955107860480000 < (26802880654879334637854851798528319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2039803184887962158594327832428543 rfl
  have hInt84 : (26802880654879334637854851798528319 : Int) * 1099511627776 ≤ (5324887951398 : Int) * 5534403579365202698955107860480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3494600394477240540360780028051456 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.hi))) = N3.frac (5324887951398) 1099511627776 := root129_rup_cert (5324887951398 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082F03.g.lo = N3.frac (5324887951391) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5324887951391 : Int) * 1099511627776 = (5324887951391 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.lo))) = q11EdgeS002G026082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082F03.g.hi = N3.frac (2662443975699) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5324887951398 : Int) * 549755813888 = (2662443975699 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F03AtanValue.hi))) = q11EdgeS002G026082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082F03.l.lo = N3.frac (975074568093) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975074568093 : Int) * 549755813888 = (975074568093 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.lo) = q11EdgeS002G026082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082F03.l.hi = N3.frac (1950149136187) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1950149136187 : Int) * 1099511627776 = (1950149136187 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F03LogValue.hi) = q11EdgeS002G026082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082F03.a.lo = N3.frac (846176522217) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846176522217 : Int) * 549755813888 = (846176522217 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G026082F03AtanValue.lo = q11EdgeS002G026082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082F03.a.hi = N3.frac (423088261109) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423088261109 : Int) * 274877906944 = (423088261109 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G026082F03AtanValue.hi = q11EdgeS002G026082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082F03_exact : edge (q11EdgeS002G026082X + frequencyEdge 3) q11EdgeS002G026082Y = q11EdgeS002G026082F03 := by
  rw [q11EdgeS002G026082F03U_exact]
  exact q11EdgeS002G026082F03AtU_exact

end Li2Lean.P0.Q11Data
end
