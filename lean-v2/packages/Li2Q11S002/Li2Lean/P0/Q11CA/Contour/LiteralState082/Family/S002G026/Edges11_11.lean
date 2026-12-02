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
def q11EdgeS002G026082F02U : Rat := ((24610743520182005615429 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082F02LogArgument : Rat := ((606567364788336624014981373584207689042854041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082F02AtanArgument : Rat := ((24610743520182005615429 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082F02U_exact : q11EdgeS002G026082X + frequencyEdge 2 = q11EdgeS002G026082F02U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 2 + (5 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (24610743520182005615429 : Int) * 5033510732905781605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G026082X + frequencyEdge 2) = N3.frac (24610743520182005615429) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082F02U = N3.frac (24610743520182005615429) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24610743520182005615429 : Int) * 5033510732905781605000 = (24610743520182005615429 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X + frequencyEdge 2) = q11EdgeS002G026082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082F02LogArgument_exact : q11EdgeS002G026082F02U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082F02LogArgument := by
  have hBridge1 : q11EdgeS002G026082F02U = N3.frac (24610743520182005615429) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24610743520182005615429 : Int) * (24610743520182005615429 : Int) * (25336230298277698684051810035956376025000000 : Int) = (605688696616180577441078873584207689042854041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082F02U * q11EdgeS002G026082F02U) = N3.frac (605688696616180577441078873584207689042854041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02U ^ 2) = (q11EdgeS002G026082F02U * q11EdgeS002G026082F02U) := pow_two q11EdgeS002G026082F02U
  have hBridge8 : (q11EdgeS002G026082F02U ^ 2) = N3.frac (605688696616180577441078873584207689042854041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((605688696616180577441078873584207689042854041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (606567364788336624014981373584207689042854041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082F02U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (606567364788336624014981373584207689042854041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082F02LogArgument = N3.frac (606567364788336624014981373584207689042854041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606567364788336624014981373584207689042854041 : Int) * 25336230298277698684051810035956376025000000 = (606567364788336624014981373584207689042854041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082F02U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082F02AtanArgument_exact : q11EdgeS002G026082F02U / q11EdgeS002G026082Y = q11EdgeS002G026082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G026082F02U = N3.frac (24610743520182005615429) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24610743520182005615429 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (24610743520182005615429 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082F02U / q11EdgeS002G026082Y) = N3.frac (24610743520182005615429) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082F02AtanArgument = N3.frac (24610743520182005615429) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24610743520182005615429 : Int) * 937373016550000000000 = (24610743520182005615429 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082F02U / q11EdgeS002G026082Y) = q11EdgeS002G026082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082F02LogK : Int := 5
def q11EdgeS002G026082F02LogDown : Rat := ((822596562761 : Rat) / 1099511627776)
def q11EdgeS002G026082F02LogUp : Rat := ((411298281381 : Rat) / 549755813888)
def q11EdgeS002G026082F02LogY : Rat := ((-276915065015 : Rat) / 1922108190537)
theorem q11EdgeS002G026082F02LogK_exact : logRed q11EdgeS002G026082F02LogArgument = q11EdgeS002G026082F02LogK := by
  have hBridge1 : q11EdgeS002G026082F02LogArgument = N3.frac (606567364788336624014981373584207689042854041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5267337782920665041281992138915999912636439 : Int) * 606567364788336624014981373584207689042854041 + (126103811057220144556451052201573499449415575 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082F02LogArgument.num = (606567364788336624014981373584207689042854041 : Int) ∧ q11EdgeS002G026082F02LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (-5267337782920665041281992138915999912636439) (126103811057220144556451052201573499449415575) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 606567364788336624014981373584207689042854041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (606567364788336624014981373584207689042854041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 606567364788336624014981373584207689042854041 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405379684772443178944828960575302016400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (606567364788336624014981373584207689042854041 : Int) * 1 * (405379684772443178944828960575302016400000000 : Int) = (606567364788336624014981373584207689042854041 : Int) * 25336230298277698684051810035956376025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082F02LogArgument / pow2z (4 : Int)) = N3.frac (606567364788336624014981373584207689042854041) (405379684772443178944828960575302016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (405379684772443178944828960575302016400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405379684772443178944828960575302016399999999 rfl
  have hInt41 : (4 : Int) * 405379684772443178944828960575302016400000000 < (606567364788336624014981373584207689042854041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198183355275237156265628278451415001528562122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G026082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G026082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 606567364788336624014981373584207689042854041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G026082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G026082F02LogDown_exact : rdn (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK) = q11EdgeS002G026082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogArgument = N3.frac (606567364788336624014981373584207689042854041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810759369544886357889657921150604032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606567364788336624014981373584207689042854041 : Int) * 1 * (810759369544886357889657921150604032800000000 : Int) = (606567364788336624014981373584207689042854041 : Int) * 25336230298277698684051810035956376025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK) = N3.frac (606567364788336624014981373584207689042854041) (810759369544886357889657921150604032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810759369544886357889657921150604032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822596562761 : Int) * 810759369544886357889657921150604032800000000 ≤ (606567364788336624014981373584207689042854041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323884265755963031308923986538783479889442816 rfl
  have hInt18 : (606567364788336624014981373584207689042854041 : Int) * 1099511627776 < ((822596562761 : Int)+1) * 810759369544886357889657921150604032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486875103788923326580733934611820552910557183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK)) = N3.frac (822596562761) 1099511627776 := root129_rdn_cert (822596562761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F02LogDown = N3.frac (822596562761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822596562761 : Int) * 1099511627776 = (822596562761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK)) = q11EdgeS002G026082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F02LogUp_exact : rup (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK) = q11EdgeS002G026082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogArgument = N3.frac (606567364788336624014981373584207689042854041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810759369544886357889657921150604032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606567364788336624014981373584207689042854041 : Int) * 1 * (810759369544886357889657921150604032800000000 : Int) = (606567364788336624014981373584207689042854041 : Int) * 25336230298277698684051810035956376025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK) = N3.frac (606567364788336624014981373584207689042854041) (810759369544886357889657921150604032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810759369544886357889657921150604032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822596562762 : Int)-1) * 810759369544886357889657921150604032800000000 < (606567364788336624014981373584207689042854041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323884265755963031308923986538783479889442815 rfl
  have hInt18 : (606567364788336624014981373584207689042854041 : Int) * 1099511627776 ≤ (822596562762 : Int) * 810759369544886357889657921150604032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486875103788923326580733934611820552910557184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK)) = N3.frac (822596562762) 1099511627776 := root129_rup_cert (822596562762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F02LogUp = N3.frac (411298281381) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822596562762 : Int) * 549755813888 = (411298281381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082F02LogArgument / pow2z q11EdgeS002G026082F02LogK)) = q11EdgeS002G026082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F02LogY_exact : logCoordinate q11EdgeS002G026082F02LogDown = q11EdgeS002G026082F02LogY := by
  have hBridge1 : q11EdgeS002G026082F02LogDown = N3.frac (822596562761) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((822596562761 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276915065015 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082F02LogDown - (1 : Rat)) = N3.frac (-276915065015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((822596562761 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922108190537 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082F02LogDown + (1 : Rat)) = N3.frac (1922108190537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276915065015 : Int) * 1099511627776 * (1922108190537 : Int) = (-276915065015 : Int) * 1099511627776 * (1922108190537 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082F02LogDown - (1 : Rat)) / (q11EdgeS002G026082F02LogDown + (1 : Rat))) = N3.frac (-276915065015) (1922108190537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082F02LogDown = ((q11EdgeS002G026082F02LogDown - (1 : Rat)) / (q11EdgeS002G026082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082F02LogDown = N3.frac (-276915065015) (1922108190537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt23 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276915065015 : Int) * 1922108190537 = (-276915065015 : Int) * 1922108190537 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082F02LogDown = q11EdgeS002G026082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082F02LogH0 : Rat := ((17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716 : Rat) / 17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791)
def q11EdgeS002G026082F02LogH1 : Rat := ((1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733 : Rat) / 4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639)
def q11EdgeS002G026082F02LogH2 : Rat := ((1313808202819314233649304992983168592620251650676383546976506025046170663456 : Rat) / 6471522282267809777099112934759103625758324339259823008163381886176618684155)
def q11EdgeS002G026082F02LogH3 : Rat := ((50869195537253608881154295080321984035388064392157 : Rat) / 350332790050840965542929280516917789794105763310799)
def q11EdgeS002G026082F02LogH4 : Rat := ((1530727275426443642680892 : Rat) / 13546499619141207753277353)
def q11EdgeS002G026082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F02LogP1 : Rat := ((76681953232261676950225 : Rat) / 3694499896129420296348369)
def q11EdgeS002G026082F02LogP2 : Rat := ((5880121951514767045142160158580679057127550625 : Rat) / 13649329482500297358815426513646147654315808960161)
def q11EdgeS002G026082F02LogP3 : Rat := ((450899236486050630492189417631161470329322587745241035996374292640625 : Rat) / 50427446355333582678694386504616391889025903942284335128545832879298327409)
def q11EdgeS002G026082F02LogP4 : Rat := ((34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625 : Rat) / 186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921)
def q11EdgeS002G026082F02LogP5 : Rat := ((2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625 : Rat) / 688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849)
def q11EdgeS002G026082F02LogP6 : Rat := ((203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625 : Rat) / 2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281)
theorem q11EdgeS002G026082F02LogH6_exact : hsum (q11EdgeS002G026082F02LogY ^ 2) 6 0 = q11EdgeS002G026082F02LogH6 := by
  have hBridge1 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt2 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge6 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge8 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082F02LogH5_exact : hsum (q11EdgeS002G026082F02LogY ^ 2) 5 1 = q11EdgeS002G026082F02LogH5 := by
  have hBridge1 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt2 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge6 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge8 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76681953232261676950225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3694499896129420296348369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH6)) = q11EdgeS002G026082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 5 0 q11EdgeS002G026082F02LogH6 q11EdgeS002G026082F02LogH5 q11EdgeS002G026082F02LogH6_exact hBridge32
theorem q11EdgeS002G026082F02LogH4_exact : hsum (q11EdgeS002G026082F02LogY ^ 2) 4 2 = q11EdgeS002G026082F02LogH4 := by
  have hBridge1 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt2 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge6 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge8 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogH4 = N3.frac (1530727275426443642680892) (13546499619141207753277353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40639498857423623259832059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76681953232261676950225 : Int) * (1 : Int) * (40639498857423623259832059 : Int) = (76681953232261676950225 : Int) * 3694499896129420296348369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH5) = N3.frac (76681953232261676950225) (40639498857423623259832059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40639498857423623259832059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13546499619141207753277353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40639498857423623259832059 + (76681953232261676950225 : Int) * 9) * (13546499619141207753277353 : Int) = (1530727275426443642680892 : Int) * 9 * 40639498857423623259832059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH5)) = N3.frac (1530727275426443642680892) (13546499619141207753277353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13546499619141207753277353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13546499619141207753277353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1530727275426443642680892 : Int) * 13546499619141207753277353 = (1530727275426443642680892 : Int) * 13546499619141207753277353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH5)) = q11EdgeS002G026082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 4 1 q11EdgeS002G026082F02LogH5 q11EdgeS002G026082F02LogH4 q11EdgeS002G026082F02LogH5_exact hBridge32
theorem q11EdgeS002G026082F02LogH3_exact : hsum (q11EdgeS002G026082F02LogY ^ 2) 3 3 = q11EdgeS002G026082F02LogH3 := by
  have hBridge1 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt2 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge6 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge8 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogH3 = N3.frac (50869195537253608881154295080321984035388064392157) (350332790050840965542929280516917789794105763310799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F02LogH4 = N3.frac (1530727275426443642680892) (13546499619141207753277353) := rfl
  have hInt19 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13546499619141207753277353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50047541435834423648989897216702541399157966187257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76681953232261676950225 : Int) * (1530727275426443642680892 : Int) * (50047541435834423648989897216702541399157966187257 : Int) = (117379157345597890309199694802777519461442600700 : Int) * 3694499896129420296348369 * 13546499619141207753277353 := rfl
  have hBridge23 : ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH4) = N3.frac (117379157345597890309199694802777519461442600700) (50047541435834423648989897216702541399157966187257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50047541435834423648989897216702541399157966187257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350332790050840965542929280516917789794105763310799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50047541435834423648989897216702541399157966187257 + (117379157345597890309199694802777519461442600700 : Int) * 7) * (350332790050840965542929280516917789794105763310799 : Int) = (50869195537253608881154295080321984035388064392157 : Int) * 7 * 50047541435834423648989897216702541399157966187257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH4)) = N3.frac (50869195537253608881154295080321984035388064392157) (350332790050840965542929280516917789794105763310799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350332790050840965542929280516917789794105763310799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350332790050840965542929280516917789794105763310799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50869195537253608881154295080321984035388064392157 : Int) * 350332790050840965542929280516917789794105763310799 = (50869195537253608881154295080321984035388064392157 : Int) * 350332790050840965542929280516917789794105763310799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH4)) = q11EdgeS002G026082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 3 2 q11EdgeS002G026082F02LogH4 q11EdgeS002G026082F02LogH3 q11EdgeS002G026082F02LogH4_exact hBridge32
theorem q11EdgeS002G026082F02LogH2_exact : hsum (q11EdgeS002G026082F02LogY ^ 2) 2 4 = q11EdgeS002G026082F02LogH2 := by
  have hBridge1 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt2 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge6 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge8 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogH2 = N3.frac (1313808202819314233649304992983168592620251650676383546976506025046170663456) (6471522282267809777099112934759103625758324339259823008163381886176618684155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F02LogH3 = N3.frac (50869195537253608881154295080321984035388064392157) (350332790050840965542929280516917789794105763310799) := rfl
  have hInt19 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350332790050840965542929280516917789794105763310799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1294304456453561955419822586951820725151664867851964601632676377235323736831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76681953232261676950225 : Int) * (50869195537253608881154295080321984035388064392157 : Int) * (1294304456453561955419822586951820725151664867851964601632676377235323736831 : Int) = (3900749273150455645896481206269573493717356564883789068765929562169385325 : Int) * 3694499896129420296348369 * 350332790050840965542929280516917789794105763310799 := rfl
  have hBridge23 : ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH3) = N3.frac (3900749273150455645896481206269573493717356564883789068765929562169385325) (1294304456453561955419822586951820725151664867851964601632676377235323736831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294304456453561955419822586951820725151664867851964601632676377235323736831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6471522282267809777099112934759103625758324339259823008163381886176618684155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1294304456453561955419822586951820725151664867851964601632676377235323736831 + (3900749273150455645896481206269573493717356564883789068765929562169385325 : Int) * 5) * (6471522282267809777099112934759103625758324339259823008163381886176618684155 : Int) = (1313808202819314233649304992983168592620251650676383546976506025046170663456 : Int) * 5 * 1294304456453561955419822586951820725151664867851964601632676377235323736831 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH3)) = N3.frac (1313808202819314233649304992983168592620251650676383546976506025046170663456) (6471522282267809777099112934759103625758324339259823008163381886176618684155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6471522282267809777099112934759103625758324339259823008163381886176618684155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6471522282267809777099112934759103625758324339259823008163381886176618684155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1313808202819314233649304992983168592620251650676383546976506025046170663456 : Int) * 6471522282267809777099112934759103625758324339259823008163381886176618684155 = (1313808202819314233649304992983168592620251650676383546976506025046170663456 : Int) * 6471522282267809777099112934759103625758324339259823008163381886176618684155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH3)) = q11EdgeS002G026082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 2 3 q11EdgeS002G026082F02LogH3 q11EdgeS002G026082F02LogH2 q11EdgeS002G026082F02LogH3_exact hBridge32
theorem q11EdgeS002G026082F02LogH1_exact : hsum (q11EdgeS002G026082F02LogY ^ 2) 1 5 = q11EdgeS002G026082F02LogH1 := by
  have hBridge1 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt2 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge6 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge8 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogH1 = N3.frac (1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733) (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F02LogH2 = N3.frac (1313808202819314233649304992983168592620251650676383546976506025046170663456) (6471522282267809777099112934759103625758324339259823008163381886176618684155) := rfl
  have hInt19 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6471522282267809777099112934759103625758324339259823008163381886176618684155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76681953232261676950225 : Int) * (1313808202819314233649304992983168592620251650676383546976506025046170663456 : Int) * (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) = (20149075832950483586940454511325341077046419599062223441933545624072371914436764578764006187695520 : Int) * 3694499896129420296348369 * 6471522282267809777099112934759103625758324339259823008163381886176618684155 := rfl
  have hBridge23 : ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH2) = N3.frac (20149075832950483586940454511325341077046419599062223441933545624072371914436764578764006187695520) (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 + (20149075832950483586940454511325341077046419599062223441933545624072371914436764578764006187695520 : Int) * 3) * (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) = (1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733 : Int) * 3 * 4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH2)) = N3.frac (1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733) (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733 : Int) * 4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 = (1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733 : Int) * 4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH2)) = q11EdgeS002G026082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 1 4 q11EdgeS002G026082F02LogH2 q11EdgeS002G026082F02LogH1 q11EdgeS002G026082F02LogH2_exact hBridge32
theorem q11EdgeS002G026082F02LogH0_exact : hsum (q11EdgeS002G026082F02LogY ^ 2) 0 6 = q11EdgeS002G026082F02LogH0 := by
  have hBridge1 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt2 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge6 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge8 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F02LogH0 = N3.frac (17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716) (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F02LogH1 = N3.frac (1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733) (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639) := rfl
  have hInt19 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76681953232261676950225 : Int) * (1614084969142127296736049065026990605877682749361668526914655808014440515103982753283292878471721733 : Int) * (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) = (123771188116653137361433425758435633373768038508140440815599024411180893820546397010956147209557396250307932757996291739925 : Int) * 3694499896129420296348369 * 4781807679927530439447325831546995794401908989287818910418166787171104429568637966113586616852078639 := rfl
  have hBridge23 : ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH1) = N3.frac (123771188116653137361433425758435633373768038508140440815599024411180893820546397010956147209557396250307932757996291739925) (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 + (123771188116653137361433425758435633373768038508140440815599024411180893820546397010956147209557396250307932757996291739925 : Int) * 1) * (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) = (17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716 : Int) * 1 * 17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH1)) = N3.frac (17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716) (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716 : Int) * 17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 = (17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716 : Int) * 17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F02LogY ^ 2) * q11EdgeS002G026082F02LogH1)) = q11EdgeS002G026082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 0 5 q11EdgeS002G026082F02LogH1 q11EdgeS002G026082F02LogH0 q11EdgeS002G026082F02LogH1_exact hBridge32
theorem q11EdgeS002G026082F02LogP0_exact : (q11EdgeS002G026082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F02LogP0 := by
  have hBridge1 : q11EdgeS002G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082F02LogP1_exact : (q11EdgeS002G026082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F02LogP1 := by
  have hBridge1 : q11EdgeS002G026082F02LogP1 = N3.frac (76681953232261676950225) (3694499896129420296348369) := rfl
  have hBridge2 : q11EdgeS002G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt4 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge8 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge10 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76681953232261676950225 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1 * 3694499896129420296348369 := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogP0 * (q11EdgeS002G026082F02LogY ^ 2)) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76681953232261676950225 : Int) * 3694499896129420296348369 = (76681953232261676950225 : Int) * 3694499896129420296348369 := rfl
  have hBridge19 : (q11EdgeS002G026082F02LogP0 * (q11EdgeS002G026082F02LogY ^ 2)) = q11EdgeS002G026082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 0 q11EdgeS002G026082F02LogP0 q11EdgeS002G026082F02LogP1 q11EdgeS002G026082F02LogP0_exact hBridge19
theorem q11EdgeS002G026082F02LogP2_exact : (q11EdgeS002G026082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F02LogP2 := by
  have hBridge1 : q11EdgeS002G026082F02LogP2 = N3.frac (5880121951514767045142160158580679057127550625) (13649329482500297358815426513646147654315808960161) := rfl
  have hBridge2 : q11EdgeS002G026082F02LogP1 = N3.frac (76681953232261676950225) (3694499896129420296348369) := rfl
  have hBridge3 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt4 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge8 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge10 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge9.trans hBridge8
  have hInt11 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13649329482500297358815426513646147654315808960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76681953232261676950225 : Int) * (76681953232261676950225 : Int) * (13649329482500297358815426513646147654315808960161 : Int) = (5880121951514767045142160158580679057127550625 : Int) * 3694499896129420296348369 * 3694499896129420296348369 := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogP1 * (q11EdgeS002G026082F02LogY ^ 2)) = N3.frac (5880121951514767045142160158580679057127550625) (13649329482500297358815426513646147654315808960161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13649329482500297358815426513646147654315808960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13649329482500297358815426513646147654315808960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5880121951514767045142160158580679057127550625 : Int) * 13649329482500297358815426513646147654315808960161 = (5880121951514767045142160158580679057127550625 : Int) * 13649329482500297358815426513646147654315808960161 := rfl
  have hBridge19 : (q11EdgeS002G026082F02LogP1 * (q11EdgeS002G026082F02LogY ^ 2)) = q11EdgeS002G026082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 1 q11EdgeS002G026082F02LogP1 q11EdgeS002G026082F02LogP2 q11EdgeS002G026082F02LogP1_exact hBridge19
theorem q11EdgeS002G026082F02LogP3_exact : (q11EdgeS002G026082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F02LogP3 := by
  have hBridge1 : q11EdgeS002G026082F02LogP3 = N3.frac (450899236486050630492189417631161470329322587745241035996374292640625) (50427446355333582678694386504616391889025903942284335128545832879298327409) := rfl
  have hBridge2 : q11EdgeS002G026082F02LogP2 = N3.frac (5880121951514767045142160158580679057127550625) (13649329482500297358815426513646147654315808960161) := rfl
  have hBridge3 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt4 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge8 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge10 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge9.trans hBridge8
  have hInt11 : (13649329482500297358815426513646147654315808960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50427446355333582678694386504616391889025903942284335128545832879298327409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5880121951514767045142160158580679057127550625 : Int) * (76681953232261676950225 : Int) * (50427446355333582678694386504616391889025903942284335128545832879298327409 : Int) = (450899236486050630492189417631161470329322587745241035996374292640625 : Int) * 13649329482500297358815426513646147654315808960161 * 3694499896129420296348369 := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogP2 * (q11EdgeS002G026082F02LogY ^ 2)) = N3.frac (450899236486050630492189417631161470329322587745241035996374292640625) (50427446355333582678694386504616391889025903942284335128545832879298327409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50427446355333582678694386504616391889025903942284335128545832879298327409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50427446355333582678694386504616391889025903942284335128545832879298327409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450899236486050630492189417631161470329322587745241035996374292640625 : Int) * 50427446355333582678694386504616391889025903942284335128545832879298327409 = (450899236486050630492189417631161470329322587745241035996374292640625 : Int) * 50427446355333582678694386504616391889025903942284335128545832879298327409 := rfl
  have hBridge19 : (q11EdgeS002G026082F02LogP2 * (q11EdgeS002G026082F02LogY ^ 2)) = q11EdgeS002G026082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 2 q11EdgeS002G026082F02LogP2 q11EdgeS002G026082F02LogP3 q11EdgeS002G026082F02LogP2_exact hBridge19
theorem q11EdgeS002G026082F02LogP4_exact : (q11EdgeS002G026082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F02LogP4 := by
  have hBridge1 : q11EdgeS002G026082F02LogP4 = N3.frac (34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625) (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921) := rfl
  have hBridge2 : q11EdgeS002G026082F02LogP3 = N3.frac (450899236486050630492189417631161470329322587745241035996374292640625) (50427446355333582678694386504616391889025903942284335128545832879298327409) := rfl
  have hBridge3 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt4 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge8 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge10 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge9.trans hBridge8
  have hInt11 : (50427446355333582678694386504616391889025903942284335128545832879298327409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (450899236486050630492189417631161470329322587745241035996374292640625 : Int) * (76681953232261676950225 : Int) * (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 : Int) = (34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625 : Int) * 50427446355333582678694386504616391889025903942284335128545832879298327409 * 3694499896129420296348369 := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogP3 * (q11EdgeS002G026082F02LogY ^ 2)) = N3.frac (34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625) (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625 : Int) * 186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 = (34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625 : Int) * 186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 := rfl
  have hBridge19 : (q11EdgeS002G026082F02LogP3 * (q11EdgeS002G026082F02LogY ^ 2)) = q11EdgeS002G026082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 3 q11EdgeS002G026082F02LogP3 q11EdgeS002G026082F02LogP4 q11EdgeS002G026082F02LogP3_exact hBridge19
theorem q11EdgeS002G026082F02LogP5_exact : (q11EdgeS002G026082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F02LogP5 := by
  have hBridge1 : q11EdgeS002G026082F02LogP5 = N3.frac (2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625) (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849) := rfl
  have hBridge2 : q11EdgeS002G026082F02LogP4 = N3.frac (34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625) (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921) := rfl
  have hBridge3 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt4 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge8 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge10 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge9.trans hBridge8
  have hInt11 : (186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34575834164685832404848632838820174611122211489202093413992581663392538702305790411937890625 : Int) * (76681953232261676950225 : Int) * (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 : Int) = (2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625 : Int) * 186304195321851835303142564865467368613061389193031905600707796902770302450726154523905972085145921 * 3694499896129420296348369 := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogP4 * (q11EdgeS002G026082F02LogY ^ 2)) = N3.frac (2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625) (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625 : Int) * 688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 = (2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625 : Int) * 688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 := rfl
  have hBridge19 : (q11EdgeS002G026082F02LogP4 * (q11EdgeS002G026082F02LogY ^ 2)) = q11EdgeS002G026082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 4 q11EdgeS002G026082F02LogP4 q11EdgeS002G026082F02LogP5 q11EdgeS002G026082F02LogP4_exact hBridge19
theorem q11EdgeS002G026082F02LogP6_exact : (q11EdgeS002G026082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F02LogP6 := by
  have hBridge1 : q11EdgeS002G026082F02LogP6 = N3.frac (203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625) (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281) := rfl
  have hBridge2 : q11EdgeS002G026082F02LogP5 = N3.frac (2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625) (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849) := rfl
  have hBridge3 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hInt4 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge8 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge10 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge9.trans hBridge8
  have hInt11 : (688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2651342498382874485277293302404514291332170455730848435835526220830466556338413407985655001805335203650869619140625 : Int) * (76681953232261676950225 : Int) * (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 : Int) = (203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625 : Int) * 688300830265056836224367820381796609820157425819133415358393746635748997322973713275454235210233177988090137888342815352849 * 3694499896129420296348369 := rfl
  have hBridge15 : (q11EdgeS002G026082F02LogP5 * (q11EdgeS002G026082F02LogY ^ 2)) = N3.frac (203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625) (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625 : Int) * 2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 = (203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625 : Int) * 2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 := rfl
  have hBridge19 : (q11EdgeS002G026082F02LogP5 * (q11EdgeS002G026082F02LogY ^ 2)) = q11EdgeS002G026082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02LogY ^ 2) 5 q11EdgeS002G026082F02LogP5 q11EdgeS002G026082F02LogP6 q11EdgeS002G026082F02LogP5_exact hBridge19
def q11EdgeS002G026082F02LogPositive : QI := ⟨((3491587568809 : Rat) / 1099511627776), ((3491587568863 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082F02LogPositive_exact : logPos q11EdgeS002G026082F02LogArgument q11EdgeS002G026082F02LogK = q11EdgeS002G026082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082F02LogArgument q11EdgeS002G026082F02LogK q11EdgeS002G026082F02LogDown q11EdgeS002G026082F02LogUp q11EdgeS002G026082F02LogY q11EdgeS002G026082F02LogH0 q11EdgeS002G026082F02LogP6 q11EdgeS002G026082F02LogPositive
    q11EdgeS002G026082F02LogDown_exact q11EdgeS002G026082F02LogUp_exact q11EdgeS002G026082F02LogY_exact q11EdgeS002G026082F02LogH0_exact q11EdgeS002G026082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F02LogDown = N3.frac (822596562761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082F02LogUp = N3.frac (411298281381) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082F02LogY = N3.frac (-276915065015) (1922108190537) := rfl
  have hBridge7 : q11EdgeS002G026082F02LogH0 = N3.frac (17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716) (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791) := rfl
  have hBridge8 : q11EdgeS002G026082F02LogP6 = N3.frac (203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625) (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (822596562761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822596562760 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922108190537 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922108190536 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276915065015 : Int) * 1 < (0 : Int) * 1922108190537 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276915065014 rfl
  have hBridge16 : q11EdgeS002G026082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082F02LogY) = N3.frac (276915065015) (1922108190537) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276915065015) (1922108190537))
  have hInt18 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276915065015 : Int) * (17790159164919778600453540815557881952091141967865898101681038521395405158443538371080948184272208964611288138558795219129716 : Int) * (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 : Int) = (-4926363081780958598403997963427167004259013693237180213628369862944928087972658804234527962275584945893000689091907106505376477858485740 : Int) * 1922108190537 * 17666387976803125463092107389799446318717373929357757660865439496984224264622991974069992037062651568360980205800798927389791 := rfl
  have hBridge22 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0) = N3.frac (-4926363081780958598403997963427167004259013693237180213628369862944928087972658804234527962275584945893000689091907106505376477858485740) (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4926363081780958598403997963427167004259013693237180213628369862944928087972658804234527962275584945893000689091907106505376477858485740 : Int) * (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 : Int) = (-9852726163561917196807995926854334008518027386474360427256739725889856175945317608469055924551169891786001378183814213010752955716971480 : Int) * 1 * 33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) = N3.frac (-9852726163561917196807995926854334008518027386474360427256739725889856175945317608469055924551169891786001378183814213010752955716971480) (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4887781479533435931109334320972483071616053015014323232563003172583287747570677575855052277264130290642142477374538385373011604395098936594407206761444342201897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276915065015 : Int) * (203310121463703412128738240156206126808425149822433275653705671301972692775057246471464226338940524515860616776296247128855826035400390625 : Int) * (4887781479533435931109334320972483071616053015014323232563003172583287747570677575855052277264130290642142477374538385373011604395098936594407206761444342201897 : Int) = (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375 : Int) * 1922108190537 * 2542927345920046231294748031205883045979057931865723501834259211027184974040966572643891199357701460388167220257301223036170949162167160264960653281 := rfl
  have hBridge32 : ((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) = N3.frac (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375) (4887781479533435931109334320972483071616053015014323232563003172583287747570677575855052277264130290642142477374538385373011604395098936594407206761444342201897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922108190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276915065015 : Int) * (-276915065015 : Int) * (3694499896129420296348369 : Int) = (76681953232261676950225 : Int) * 1922108190537 * 1922108190537 := rfl
  have hBridge37 : (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) = N3.frac (76681953232261676950225) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082F02LogY ^ 2) = (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogY) := pow_two q11EdgeS002G026082F02LogY
  have hBridge39 : (q11EdgeS002G026082F02LogY ^ 2) = N3.frac (76681953232261676950225) (3694499896129420296348369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3694499896129420296348369 - (76681953232261676950225 : Int) * 1) * (3694499896129420296348369 : Int) = (3617817942897158619398144 : Int) * 1 * 3694499896129420296348369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2)) = N3.frac (3617817942897158619398144) (3694499896129420296348369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4887781479533435931109334320972483071616053015014323232563003172583287747570677575855052277264130290642142477374538385373011604395098936594407206761444342201897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3694499896129420296348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4786332124719333613041185987538632940703850781337017437452888201671378166859671502681139043913726185720576550430485711176085144106672554975817103341989734121472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3617817942897158619398144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375 : Int) * 3694499896129420296348369 * (4786332124719333613041185987538632940703850781337017437452888201671378166859671502681139043913726185720576550430485711176085144106672554975817103341989734121472 : Int) = (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375 : Int) * 4887781479533435931109334320972483071616053015014323232563003172583287747570677575855052277264130290642142477374538385373011604395098936594407206761444342201897 * (3617817942897158619398144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))) = N3.frac (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375) (4786332124719333613041185987538632940703850781337017437452888201671378166859671502681139043913726185720576550430485711176085144106672554975817103341989734121472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4786332124719333613041185987538632940703850781337017437452888201671378166859671502681139043913726185720576550430485711176085144106672554975817103341989734121472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375 : Int) * (2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 : Int) = (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375 : Int) * 1 * 4786332124719333613041185987538632940703850781337017437452888201671378166859671502681139043913726185720576550430485711176085144106672554975817103341989734121472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2)))) = N3.frac (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375) (2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G026082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G026082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G026082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411298281381 : Int) * 1099511627776 - (822596562761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G026082F02LogUp - q11EdgeS002G026082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822596562761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (822596562761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (822596562761 : Int) = (1 : Int) * 1099511627776 * (822596562761 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082F02LogUp - q11EdgeS002G026082F02LogDown) / q11EdgeS002G026082F02LogDown) = N3.frac (1) (822596562761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9852726163561917196807995926854334008518027386474360427256739725889856175945317608469055924551169891786001378183814213010752955716971480 : Int) * 2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 - (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375 : Int) * 33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767) * (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) = (-53468054255814955230865572782861137464019706287962875014856402614454446716766971293380531166761425734080858770590246083988495427316206158743571531324072923696555 : Int) * 33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 * 2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) = N3.frac (-53468054255814955230865572782861137464019706287962875014856402614454446716766971293380531166761425734080858770590246083988495427316206158743571531324072923696555) (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53468054255814955230865572782861137464019706287962875014856402614454446716766971293380531166761425734080858770590246083988495427316206158743571531324072923696555 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672) * (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 : Int) = (55806753597991898230673896541389876095076788125830390131090172134856446661983427461867645542063497861667468784007565115599576907463279937205245855328613722983426202090616352837 : Int) * 184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) + ((q11EdgeS002G026082F02LogK : Rat) * L2.lo)) = N3.frac (55806753597991898230673896541389876095076788125830390131090172134856446661983427461867645542063497861667468784007565115599576907463279937205245855328613722983426202090616352837) (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9852726163561917196807995926854334008518027386474360427256739725889856175945317608469055924551169891786001378183814213010752955716971480 : Int) * 2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 + (56299635503328977332306889322772503360896384812840226233145322594259987917559598176992395578894390772527744093286074984587618149154428861478271484375 : Int) * 33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767) * (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) = (-53468054247144811363352910273685876508312740770384831753679007774550067037250933154076353047504596814931122591620973493622439879689712963773789486656419115102805 : Int) * 33956709027417667813750160711973499894994317398062257240049819608987598769709108565766746017748491846565628822207447497394161627496607767 * 2393166062359666806520592993769316470351925390668508718726444100835689083429835751340569521956863092860288275215242855588042572053336277487908551670994867060736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) = N3.frac (-53468054247144811363352910273685876508312740770384831753679007774550067037250933154076353047504596814931122591620973493622439879689712963773789486656419115102805) (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822596562761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53468054247144811363352910273685876508312740770384831753679007774550067037250933154076353047504596814931122591620973493622439879689712963773789486656419115102805 : Int) * 822596562761 + (1 : Int) * 184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672) * (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) = (-53468054246920796584852998311175568013916319254607305951699327198112890927225254442700270425977636216950090131280254862133329885917253490757823691261544867885653 : Int) * 184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 * 822596562761 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) + ((q11EdgeS002G026082F02LogUp - q11EdgeS002G026082F02LogDown) / q11EdgeS002G026082F02LogDown)) = N3.frac (-53468054246920796584852998311175568013916319254607305951699327198112890927225254442700270425977636216950090131280254862133329885917253490757823691261544867885653) (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53468054246920796584852998311175568013916319254607305951699327198112890927225254442700270425977636216950090131280254862133329885917253490757823691261544867885653 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672) * (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 : Int) = (55806753598840111297436243133882365067799205512453463318369164472250105456982683388906029124932481729445950067697386693873958213859461155103342343356478419738239090464309153723 : Int) * 184273786801694344102085660520237368217098255081475171341936195764348059424097352853223853190678458150242197191573699880279278048106893366568958478666604763676672 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) + ((q11EdgeS002G026082F02LogUp - q11EdgeS002G026082F02LogDown) / q11EdgeS002G026082F02LogDown)) + ((q11EdgeS002G026082F02LogK : Rat) * L2.hi)) = N3.frac (55806753598840111297436243133882365067799205512453463318369164472250105456982683388906029124932481729445950067697386693873958213859461155103342343356478419738239090464309153723) (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491587568809 : Int) * 17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 ≤ (55806753597991898230673896541389876095076788125830390131090172134856446661983427461867645542063497861667468784007565115599576907463279937205245855328613722983426202090616352837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4573513707425017940681545749492998479222897422167756773059296265314075021015516906419475755954819680695181876613846824455382991780254280305199139939222325423120362934225600512 rfl
  have hInt115 : (55806753597991898230673896541389876095076788125830390131090172134856446661983427461867645542063497861667468784007565115599576907463279937205245855328613722983426202090616352837 : Int) * 1099511627776 < ((3491587568809 : Int)+1) * 17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13000204058544672773399804626658789108619877453613795669676012931572756207631462697655369862357868970412815749840859356143760804006307053023902277475119101776879637065774399487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) + ((q11EdgeS002G026082F02LogK : Rat) * L2.lo))) = N3.frac (3491587568809) 1099511627776 := root129_rdn_cert (3491587568809 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491587568863 : Int)-1) * 17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 < (55806753598840111297436243133882365067799205512453463318369164472250105456982683388906029124932481729445950067697386693873958213859461155103342343356478419738239090464309153723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5786601847772074151273467265203459295174956910450838444820683820282592949514621922604098589584634386917070685988806607671373056506718457289232791348070341886277241272740610047 rfl
  have hInt119 : (55806753598840111297436243133882365067799205512453463318369164472250105456982683388906029124932481729445950067697386693873958213859461155103342343356478419738239090464309153723 : Int) * 1099511627776 ≤ (3491587568863 : Int) * 17573717765969690714081350376151787587842774875781552442735309196886831228646979604074845618312688651107997626454706180599143795786561333329101417414341427200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11787115918197616562807883110948328292667817965330713997914625376604238279132357681470747028728054264190926940465899572927770739279842876039868626066271085313722758727259389952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) + ((q11EdgeS002G026082F02LogUp - q11EdgeS002G026082F02LogDown) / q11EdgeS002G026082F02LogDown)) + ((q11EdgeS002G026082F02LogK : Rat) * L2.hi))) = N3.frac (3491587568863) 1099511627776 := root129_rup_cert (3491587568863 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082F02LogPositive.lo = N3.frac (3491587568809) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G026082F02LogPositive.hi = N3.frac (3491587568863) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491587568809 : Int) * 1099511627776 = (3491587568809 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) + ((q11EdgeS002G026082F02LogK : Rat) * L2.lo))) = q11EdgeS002G026082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491587568863 : Int) * 1099511627776 = (3491587568863 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082F02LogY * q11EdgeS002G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F02LogY) * q11EdgeS002G026082F02LogP6) / ((1 : Rat) - (q11EdgeS002G026082F02LogY ^ 2))))) + ((q11EdgeS002G026082F02LogUp - q11EdgeS002G026082F02LogDown) / q11EdgeS002G026082F02LogDown)) + ((q11EdgeS002G026082F02LogK : Rat) * L2.hi))) = q11EdgeS002G026082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082F02LogValue : QI := ⟨((3491587568809 : Rat) / 1099511627776), ((3491587568863 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082F02LogValue_exact : logI q11EdgeS002G026082F02LogArgument = q11EdgeS002G026082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082F02LogArgument q11EdgeS002G026082F02LogK q11EdgeS002G026082F02LogPositive q11EdgeS002G026082F02LogValue q11EdgeS002G026082F02LogK_exact q11EdgeS002G026082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F02LogArgument = N3.frac (606567364788336624014981373584207689042854041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (606567364788336624014981373584207689042854041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606567364788336624014981373584207689042854040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F02LogPositive.lo = N3.frac (3491587568809) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082F02LogPositive.hi = N3.frac (3491587568863) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082F02LogValue.lo = N3.frac (3491587568809) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082F02LogValue.hi = N3.frac (3491587568863) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3491587568809 : Int) * 1099511627776 = (3491587568809 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082F02LogPositive.lo = q11EdgeS002G026082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3491587568863 : Int) * 1099511627776 = (3491587568863 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082F02LogPositive.hi = q11EdgeS002G026082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082F02AtanMagnitude : Rat := ((24610743520182005615429 : Rat) / 937373016550000000000)
def q11EdgeS002G026082F02AtanReduced : Rat := ((937373016550000000000 : Rat) / 24610743520182005615429)
def q11EdgeS002G026082F02AtanRatio : Rat := ((937373016550000000000 : Rat) / 24610743520182005615429)
def q11EdgeS002G026082F02AtanDown : Rat := ((41878154977 : Rat) / 1099511627776)
def q11EdgeS002G026082F02AtanUp : Rat := ((20939077489 : Rat) / 549755813888)
def q11EdgeS002G026082F02AtanIndex : Nat := 0
theorem q11EdgeS002G026082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082F02AtanArgument = q11EdgeS002G026082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082F02AtanArgument = N3.frac (24610743520182005615429) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (24610743520182005615429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24610743520182005615429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082F02AtanMagnitude = N3.frac (24610743520182005615429) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24610743520182005615429 : Int) * 937373016550000000000 = (24610743520182005615429 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082F02AtanArgument = q11EdgeS002G026082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082F02AtanMagnitude = q11EdgeS002G026082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G026082F02AtanMagnitude = N3.frac (24610743520182005615429) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (24610743520182005615429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23673370503632005615428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (24610743520182005615429 : Int) = (937373016550000000000 : Int) * 1 * (24610743520182005615429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082F02AtanMagnitude) = N3.frac (937373016550000000000) (24610743520182005615429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082F02AtanReduced = N3.frac (937373016550000000000) (24610743520182005615429) := rfl
  have hInt14 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 24610743520182005615429 = (937373016550000000000 : Int) * 24610743520182005615429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082F02AtanMagnitude) = q11EdgeS002G026082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082F02AtanIndex_exact : atIdx q11EdgeS002G026082F02AtanReduced = q11EdgeS002G026082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G026082F02AtanReduced = N3.frac (937373016550000000000) (24610743520182005615429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24610743520182005615429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24610743520182005615428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 24610743520182005615429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17111759387782005615428 rfl
  have hBridge13 : q11EdgeS002G026082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082F02AtanIndex]
theorem q11EdgeS002G026082F02AtanRatio_exact : (q11EdgeS002G026082F02AtanReduced - (q11EdgeS002G026082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082F02AtanReduced * ((q11EdgeS002G026082F02AtanIndex : Rat) / 4)) = q11EdgeS002G026082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G026082F02AtanReduced = N3.frac (937373016550000000000) (24610743520182005615429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 24610743520182005615429) * (24610743520182005615429 : Int) = (937373016550000000000 : Int) * 24610743520182005615429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082F02AtanReduced - ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (24610743520182005615429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24610743520182005615429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082F02AtanReduced * ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082F02AtanReduced * ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (24610743520182005615429 : Int) = (937373016550000000000 : Int) * 24610743520182005615429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F02AtanReduced - ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F02AtanReduced * ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (24610743520182005615429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082F02AtanRatio = N3.frac (937373016550000000000) (24610743520182005615429) := rfl
  have hInt35 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24610743520182005615429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 24610743520182005615429 = (937373016550000000000 : Int) * 24610743520182005615429 := rfl
  have hBridge38 : ((q11EdgeS002G026082F02AtanReduced - ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F02AtanReduced * ((q11EdgeS002G026082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082F02AtanDown_exact : rdn q11EdgeS002G026082F02AtanRatio = q11EdgeS002G026082F02AtanDown := by
  have hBridge1 : q11EdgeS002G026082F02AtanRatio = N3.frac (937373016550000000000) (24610743520182005615429) := rfl
  have hInt2 : 0 < (24610743520182005615429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41878154977 : Int) * 24610743520182005615429 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22809329283180075659867 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((41878154977 : Int)+1) * 24610743520182005615429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1801414237001929955561 rfl
  have hBridge5 : (rdn q11EdgeS002G026082F02AtanRatio) = N3.frac (41878154977) 1099511627776 := root129_rdn_cert (41878154977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41878154977 : Int) * 1099511627776 = (41878154977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082F02AtanRatio) = q11EdgeS002G026082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082F02AtanUp_exact : rup q11EdgeS002G026082F02AtanRatio = q11EdgeS002G026082F02AtanUp := by
  have hBridge1 : q11EdgeS002G026082F02AtanRatio = N3.frac (937373016550000000000) (24610743520182005615429) := rfl
  have hInt2 : 0 < (24610743520182005615429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41878154978 : Int)-1) * 24610743520182005615429 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22809329283180075659866 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (41878154978 : Int) * 24610743520182005615429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1801414237001929955562 rfl
  have hBridge5 : (rup q11EdgeS002G026082F02AtanRatio) = N3.frac (41878154978) 1099511627776 := root129_rup_cert (41878154978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F02AtanUp = N3.frac (20939077489) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41878154978 : Int) * 549755813888 = (20939077489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082F02AtanRatio) = q11EdgeS002G026082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082F02AtanH0 : Rat := ((8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G026082F02AtanH1 : Rat := ((2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G026082F02AtanH2 : Rat := ((1223157685444642410303674246085697697331717654732262207938410198531059505413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G026082F02AtanH3 : Rat := ((144525601256111465734860484078978507024877149457599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G026082F02AtanH4 : Rat := ((13282399996982422252933175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F02AtanP1 : Rat := ((1753779864277629870529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082F02AtanP2 : Rat := ((3075743812345661849234452801121949302739841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082F02AtanP3 : Rat := ((5394177565768334715342286108663847144515621347221387881800045889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082F02AtanP4 : Rat := ((9460199999182625931774172394529986029092613860120340724281595025928015391629328705281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082F02AtanP5 : Rat := ((16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082F02AtanP6 : Rat := ((29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082F02AtanH6_exact : hsum (-q11EdgeS002G026082F02AtanDown ^ 2) 6 0 = q11EdgeS002G026082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge8 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (-1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082F02AtanH5_exact : hsum (-q11EdgeS002G026082F02AtanDown ^ 2) 5 1 = q11EdgeS002G026082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge8 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (-1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1753779864277629870529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH6)) = q11EdgeS002G026082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F02AtanDown ^ 2) 5 0 q11EdgeS002G026082F02AtanH6 q11EdgeS002G026082F02AtanH5 q11EdgeS002G026082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0a14d973a9bc12d2 : q11EdgeS002G026082F02AtanH4 = N3.frac (13282399996982422252933175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanH4_exact : hsum (-q11EdgeS002G026082F02AtanDown ^ 2) 4 2 = q11EdgeS002G026082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge8 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (-1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F02AtanH4 = N3.frac (13282399996982422252933175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a14d973a9bc12d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1753779864277629870529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1753779864277629870529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH5) = N3.frac (-1753779864277629870529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1753779864277629870529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282399996982422252933175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH5)) = N3.frac (13282399996982422252933175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282399996982422252933175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282399996982422252933175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH5)) = q11EdgeS002G026082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F02AtanDown ^ 2) 4 1 q11EdgeS002G026082F02AtanH5 q11EdgeS002G026082F02AtanH4 q11EdgeS002G026082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9ad05f08578768e : q11EdgeS002G026082F02AtanH3 = N3.frac (144525601256111465734860484078978507024877149457599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanH3_exact : hsum (-q11EdgeS002G026082F02AtanDown ^ 2) 3 3 = q11EdgeS002G026082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge8 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (-1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F02AtanH3 = N3.frac (144525601256111465734860484078978507024877149457599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9ad05f08578768e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F02AtanH4 = N3.frac (13282399996982422252933175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a14d973a9bc12d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1753779864277629870529 : Int) * (13282399996982422252933175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23294405663989023900616337133358845865738899575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH4) = N3.frac (-23294405663989023900616337133358845865738899575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23294405663989023900616337133358845865738899575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144525601256111465734860484078978507024877149457599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH4)) = N3.frac (144525601256111465734860484078978507024877149457599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144525601256111465734860484078978507024877149457599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144525601256111465734860484078978507024877149457599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH4)) = q11EdgeS002G026082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F02AtanDown ^ 2) 3 2 q11EdgeS002G026082F02AtanH4 q11EdgeS002G026082F02AtanH3 q11EdgeS002G026082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_697199e9e34fd750 : q11EdgeS002G026082F02AtanH2 = N3.frac (1223157685444642410303674246085697697331717654732262207938410198531059505413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanH2_exact : hsum (-q11EdgeS002G026082F02AtanDown ^ 2) 2 4 = q11EdgeS002G026082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge8 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (-1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F02AtanH2 = N3.frac (1223157685444642410303674246085697697331717654732262207938410198531059505413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_697199e9e34fd750
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F02AtanH3 = N3.frac (144525601256111465734860484078978507024877149457599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9ad05f08578768e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1753779864277629870529 : Int) * (144525601256111465734860484078978507024877149457599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-253466089355586019510184385828966827345737160508346007972579792945199871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH3) = N3.frac (-253466089355586019510184385828966827345737160508346007972579792945199871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-253466089355586019510184385828966827345737160508346007972579792945199871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223157685444642410303674246085697697331717654732262207938410198531059505413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH3)) = N3.frac (1223157685444642410303674246085697697331717654732262207938410198531059505413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223157685444642410303674246085697697331717654732262207938410198531059505413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223157685444642410303674246085697697331717654732262207938410198531059505413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH3)) = q11EdgeS002G026082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F02AtanDown ^ 2) 2 3 q11EdgeS002G026082F02AtanH3 q11EdgeS002G026082F02AtanH2 q11EdgeS002G026082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20387d21b579b672 : q11EdgeS002G026082F02AtanH1 = N3.frac (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanH1_exact : hsum (-q11EdgeS002G026082F02AtanDown ^ 2) 1 5 = q11EdgeS002G026082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge8 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (-1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F02AtanH1 = N3.frac (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20387d21b579b672
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F02AtanH2 = N3.frac (1223157685444642410303674246085697697331717654732262207938410198531059505413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_697199e9e34fd750
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1753779864277629870529 : Int) * (1223157685444642410303674246085697697331717654732262207938410198531059505413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2145149319569244855717557398169789016485296888151583972699066239305235038603389640305005964673477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH2) = N3.frac (-2145149319569244855717557398169789016485296888151583972699066239305235038603389640305005964673477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2145149319569244855717557398169789016485296888151583972699066239305235038603389640305005964673477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH2)) = N3.frac (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH2)) = q11EdgeS002G026082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F02AtanDown ^ 2) 1 4 q11EdgeS002G026082F02AtanH2 q11EdgeS002G026082F02AtanH1 q11EdgeS002G026082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e33131d6da0eb15d : q11EdgeS002G026082F02AtanH0 = N3.frac (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanH0_exact : hsum (-q11EdgeS002G026082F02AtanDown ^ 2) 0 6 = q11EdgeS002G026082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge8 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (-1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F02AtanH0 = N3.frac (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e33131d6da0eb15d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F02AtanH1 = N3.frac (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20387d21b579b672
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1753779864277629870529 : Int) * (2464919877169081900310532513227662903349638426433782365316133990795358548238036445636216204447071803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4322926847636824546494278059840999274216815055718429198399502076657342826579472468736386107984947833737667130700056593787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH1) = N3.frac (-4322926847636824546494278059840999274216815055718429198399502076657342826579472468736386107984947833737667130700056593787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4322926847636824546494278059840999274216815055718429198399502076657342826579472468736386107984947833737667130700056593787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH1)) = N3.frac (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F02AtanDown ^ 2)) * q11EdgeS002G026082F02AtanH1)) = q11EdgeS002G026082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F02AtanDown ^ 2) 0 5 q11EdgeS002G026082F02AtanH1 q11EdgeS002G026082F02AtanH0 q11EdgeS002G026082F02AtanH1_exact hBridge33
theorem q11EdgeS002G026082F02AtanP0_exact : (q11EdgeS002G026082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0eebda69839033b3 : q11EdgeS002G026082F02AtanP1 = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanP1_exact : (q11EdgeS002G026082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G026082F02AtanP1 = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0eebda69839033b3
  have hBridge2 : q11EdgeS002G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge10 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1753779864277629870529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02AtanP0 * (q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1753779864277629870529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1753779864277629870529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F02AtanP0 * (q11EdgeS002G026082F02AtanDown ^ 2)) = q11EdgeS002G026082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02AtanDown ^ 2) 0 q11EdgeS002G026082F02AtanP0 q11EdgeS002G026082F02AtanP1 q11EdgeS002G026082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6b991810710de08 : q11EdgeS002G026082F02AtanP2 = N3.frac (3075743812345661849234452801121949302739841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanP2_exact : (q11EdgeS002G026082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G026082F02AtanP2 = N3.frac (3075743812345661849234452801121949302739841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6b991810710de08
  have hBridge2 : q11EdgeS002G026082F02AtanP1 = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0eebda69839033b3
  have hBridge3 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge10 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1753779864277629870529 : Int) * (1753779864277629870529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3075743812345661849234452801121949302739841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02AtanP1 * (q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (3075743812345661849234452801121949302739841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3075743812345661849234452801121949302739841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3075743812345661849234452801121949302739841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F02AtanP1 * (q11EdgeS002G026082F02AtanDown ^ 2)) = q11EdgeS002G026082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02AtanDown ^ 2) 1 q11EdgeS002G026082F02AtanP1 q11EdgeS002G026082F02AtanP2 q11EdgeS002G026082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b4261a9990a19657 : q11EdgeS002G026082F02AtanP3 = N3.frac (5394177565768334715342286108663847144515621347221387881800045889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanP3_exact : (q11EdgeS002G026082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G026082F02AtanP3 = N3.frac (5394177565768334715342286108663847144515621347221387881800045889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4261a9990a19657
  have hBridge2 : q11EdgeS002G026082F02AtanP2 = N3.frac (3075743812345661849234452801121949302739841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6b991810710de08
  have hBridge3 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge10 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3075743812345661849234452801121949302739841 : Int) * (1753779864277629870529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5394177565768334715342286108663847144515621347221387881800045889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02AtanP2 * (q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (5394177565768334715342286108663847144515621347221387881800045889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5394177565768334715342286108663847144515621347221387881800045889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5394177565768334715342286108663847144515621347221387881800045889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F02AtanP2 * (q11EdgeS002G026082F02AtanDown ^ 2)) = q11EdgeS002G026082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02AtanDown ^ 2) 2 q11EdgeS002G026082F02AtanP2 q11EdgeS002G026082F02AtanP3 q11EdgeS002G026082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68cc0661a4641a26 : q11EdgeS002G026082F02AtanP4 = N3.frac (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanP4_exact : (q11EdgeS002G026082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G026082F02AtanP4 = N3.frac (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68cc0661a4641a26
  have hBridge2 : q11EdgeS002G026082F02AtanP3 = N3.frac (5394177565768334715342286108663847144515621347221387881800045889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4261a9990a19657
  have hBridge3 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge10 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5394177565768334715342286108663847144515621347221387881800045889 : Int) * (1753779864277629870529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02AtanP3 * (q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F02AtanP3 * (q11EdgeS002G026082F02AtanDown ^ 2)) = q11EdgeS002G026082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02AtanDown ^ 2) 3 q11EdgeS002G026082F02AtanP3 q11EdgeS002G026082F02AtanP4 q11EdgeS002G026082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d25e3d10604abd27 : q11EdgeS002G026082F02AtanP5 = N3.frac (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanP5_exact : (q11EdgeS002G026082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G026082F02AtanP5 = N3.frac (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d25e3d10604abd27
  have hBridge2 : q11EdgeS002G026082F02AtanP4 = N3.frac (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68cc0661a4641a26
  have hBridge3 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge10 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9460199999182625931774172394529986029092613860120340724281595025928015391629328705281 : Int) * (1753779864277629870529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02AtanP4 * (q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F02AtanP4 * (q11EdgeS002G026082F02AtanDown ^ 2)) = q11EdgeS002G026082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02AtanDown ^ 2) 4 q11EdgeS002G026082F02AtanP4 q11EdgeS002G026082F02AtanP5 q11EdgeS002G026082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d36d8fc3c3c33cf : q11EdgeS002G026082F02AtanP6 = N3.frac (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanP6_exact : (q11EdgeS002G026082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G026082F02AtanP6 = N3.frac (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d36d8fc3c3c33cf
  have hBridge2 : q11EdgeS002G026082F02AtanP5 = N3.frac (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d25e3d10604abd27
  have hBridge3 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41878154977 : Int) * (41878154977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1753779864277629870529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F02AtanDown ^ 2) = (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanDown) := pow_two q11EdgeS002G026082F02AtanDown
  have hBridge10 : (q11EdgeS002G026082F02AtanDown ^ 2) = N3.frac (1753779864277629870529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16591108270605739918741299684056054711183430308071527392399638333916776620907596146410978020590347228563649 : Int) * (1753779864277629870529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F02AtanP5 * (q11EdgeS002G026082F02AtanDown ^ 2)) = N3.frac (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F02AtanP5 * (q11EdgeS002G026082F02AtanDown ^ 2)) = q11EdgeS002G026082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F02AtanDown ^ 2) 5 q11EdgeS002G026082F02AtanP5 q11EdgeS002G026082F02AtanP6 q11EdgeS002G026082F02AtanP5_exact hBridge19
def q11EdgeS002G026082F02AtanSeries : QI := ⟨((5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Rat) / (45045 * 2 ^ 520)), ((5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082F02AtanShifted : QI := ⟨((5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Rat) / (45045 * 2 ^ 520)), ((5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082F02AtanPositive : QI := ⟨((4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G026082F02AtanValue : QI := ⟨((842625452185 : Rat) / 549755813888), ((421312726093 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c717fd8561a9fcc0 : q11EdgeS002G026082F02AtanSeries.lo = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba2b990c6dda10c7 : q11EdgeS002G026082F02AtanSeries.hi = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanSeries_exact : atser q11EdgeS002G026082F02AtanRatio = q11EdgeS002G026082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082F02AtanRatio q11EdgeS002G026082F02AtanDown q11EdgeS002G026082F02AtanUp q11EdgeS002G026082F02AtanH0 q11EdgeS002G026082F02AtanP6 q11EdgeS002G026082F02AtanSeries
    q11EdgeS002G026082F02AtanDown_exact q11EdgeS002G026082F02AtanUp_exact q11EdgeS002G026082F02AtanH0_exact q11EdgeS002G026082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F02AtanDown = N3.frac (41878154977) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082F02AtanUp = N3.frac (20939077489) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082F02AtanH0 = N3.frac (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e33131d6da0eb15d
  have hBridge7 : q11EdgeS002G026082F02AtanP6 = N3.frac (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d36d8fc3c3c33cf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41878154977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41878154977 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (41878154977 : Int) * (8943172900723501438611265652930595145278213757097541042759835168336686667461775266922984763007692638091666823754870007954053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (374523580722605428672245034671544557718804865501464257494314560970578647574653887851746297828645768941184796777455791251589054229271781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanH0) = N3.frac (374523580722605428672245034671544557718804865501464257494314560970578647574653887851746297828645768941184796777455791251589054229271781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41878154977 : Int) * (29097151611038396993410380281131464611685506759787557657314905084528939658805443488943159153658627518103896055777015842505800321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1218535024556331213187690753173728303919156777271164451169356652821948220072935865121177204980892159756271832211328905607042129864254347617 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanP6) = N3.frac (1218535024556331213187690753173728303919156777271164451169356652821948220072935865121177204980892159756271832211328905607042129864254347617) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1218535024556331213187690753173728303919156777271164451169356652821948220072935865121177204980892159756271832211328905607042129864254347617 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1218535024556331213187690753173728303919156777271164451169356652821948220072935865121177204980892159756271832211328905607042129864254347617 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanP6) / (13 : Rat)) = N3.frac (1218535024556331213187690753173728303919156777271164451169356652821948220072935865121177204980892159756271832211328905607042129864254347617) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((374523580722605428672245034671544557718804865501464257494314560970578647574653887851746297828645768941184796777455791251589054229271781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1218535024556331213187690753173728303919156777271164451169356652821948220072935865121177204980892159756271832211328905607042129864254347617 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanH0) - ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanP6) / (13 : Rat))) = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((374523580722605428672245034671544557718804865501464257494314560970578647574653887851746297828645768941184796777455791251589054229271781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1218535024556331213187690753173728303919156777271164451169356652821948220072935865121177204980892159756271832211328905607042129864254347617 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5886025948271059491208921909114791275942648059653542483002663395259360360277849531487713253354519565254718097366378544614489408293270035581967040359979916345833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanH0) + ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanP6) / (13 : Rat))) = N3.frac (5886025948271059491208921909114791275942648059653542483002663395259360360277849531487713253354519565254718097366378544614489408293270035581967040359979916345833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20939077489 : Int) * 1099511627776 - (41878154977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082F02AtanUp - q11EdgeS002G026082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5886025948271059491208921909114791275942648059653542483002663395259360360277849531487713253354519565254718097366378544614489408293270035581967040359979916345833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanH0) + ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F02AtanUp - q11EdgeS002G026082F02AtanDown)) = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082F02AtanSeries.lo = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c717fd8561a9fcc0
  have hBridge52 : q11EdgeS002G026082F02AtanSeries.hi = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba2b990c6dda10c7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanH0) - ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanP6) / (13 : Rat))) = q11EdgeS002G026082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanH0) + ((q11EdgeS002G026082F02AtanDown * q11EdgeS002G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F02AtanUp - q11EdgeS002G026082F02AtanDown)) = q11EdgeS002G026082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ee777f0206ec4bd : q11EdgeS002G026082F02AtanShifted.lo = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea138377b37d4231 : q11EdgeS002G026082F02AtanShifted.hi = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanShifted_exact : atanS q11EdgeS002G026082F02AtanReduced = q11EdgeS002G026082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082F02AtanReduced q11EdgeS002G026082F02AtanRatio q11EdgeS002G026082F02AtanIndex q11EdgeS002G026082F02AtanSeries q11EdgeS002G026082F02AtanShifted
    q11EdgeS002G026082F02AtanIndex_exact q11EdgeS002G026082F02AtanRatio_exact q11EdgeS002G026082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F02AtanSeries.lo = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c717fd8561a9fcc0
  have hBridge5 : q11EdgeS002G026082F02AtanSeries.hi = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba2b990c6dda10c7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082F02AtanSeries.lo) = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082F02AtanSeries.hi) = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082F02AtanShifted.lo = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ee777f0206ec4bd
  have hBridge17 : q11EdgeS002G026082F02AtanShifted.hi = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea138377b37d4231
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082F02AtanSeries.lo) = q11EdgeS002G026082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082F02AtanSeries.hi) = q11EdgeS002G026082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_785496a2d566b43a : q11EdgeS002G026082F02AtanPositive.lo = N3.frac (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5724273d6dfa0f31 : q11EdgeS002G026082F02AtanPositive.hi = N3.frac (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F02AtanPositive_exact : atanP q11EdgeS002G026082F02AtanMagnitude = q11EdgeS002G026082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082F02AtanMagnitude q11EdgeS002G026082F02AtanReduced q11EdgeS002G026082F02AtanShifted q11EdgeS002G026082F02AtanPositive
    q11EdgeS002G026082F02AtanReduced_exact q11EdgeS002G026082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F02AtanMagnitude = N3.frac (24610743520182005615429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (24610743520182005615429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23673370503632005615428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082F02AtanShifted.lo = N3.frac (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ee777f0206ec4bd
  have hBridge24 : q11EdgeS002G026082F02AtanShifted.hi = N3.frac (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea138377b37d4231
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5886025948411678654657905779177375323158681235895988086339007020749811085524174401462849595712838753667213093207272948726853169621595489646440581171601757323753 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F02AtanShifted.hi) = N3.frac (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5886025948271059482764474188939415968551951140159605336842906928770190713674207927431612088249074019964960066848795877503525611068760719725165080400697287360023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F02AtanShifted.lo) = N3.frac (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082F02AtanPositive.lo = N3.frac (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_785496a2d566b43a
  have hBridge46 : q11EdgeS002G026082F02AtanPositive.hi = N3.frac (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5724273d6dfa0f31
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F02AtanShifted.hi) = q11EdgeS002G026082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F02AtanShifted.lo) = q11EdgeS002G026082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082F02AtanValue_exact : atanI q11EdgeS002G026082F02AtanArgument = q11EdgeS002G026082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082F02AtanArgument q11EdgeS002G026082F02AtanMagnitude q11EdgeS002G026082F02AtanPositive q11EdgeS002G026082F02AtanValue
    q11EdgeS002G026082F02AtanMagnitude_exact q11EdgeS002G026082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F02AtanArgument = N3.frac (24610743520182005615429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (24610743520182005615429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24610743520182005615429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F02AtanPositive.lo = N3.frac (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_785496a2d566b43a
  have hBridge10 : q11EdgeS002G026082F02AtanPositive.hi = N3.frac (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5724273d6dfa0f31
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1685250904370 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1202638097232495539782977827763897688716025327658537974538653049152810274951327984577217919001090153192079754072643995330527601470798349611816250094868117440112748749737951232 rfl
  have hInt13 : (4520007560238080246615895266344995597850297702543618204828231532840363520911018424976241422776045456715731111560210706987689055036114595929900204980676263415875157011614749307 : Int) * 1099511627776 < ((1685250904370 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1746359501421138670911904770108086387515947491621659094306844144364996662229643321917120107175316901985154059657874872641676224951389800989927420410400720959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G026082F02AtanPositive.lo) = N3.frac (1685250904370) 1099511627776 := root129_rdn_cert (1685250904370 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1685250904372 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1202638290537685542411127079310102516118722293713634442158390855335895028709952596317144970437851501796156101869018481659225106814031096494690347882673333945878453218101428223 rfl
  have hInt17 : (4520007560240762344483221881044157463869263030750117993936047358774144350383853975100004878914735132540314256203850559936749654161393219664316802359302563474527529233769999749 : Int) * 1099511627776 ≤ (1685250904372 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1746359308115948668283755518561881560113250525566562626687106338181911908471018710177193055738555553381077711861500386312978719608157054107053322622595504454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G026082F02AtanPositive.hi) = N3.frac (1685250904372) 1099511627776 := root129_rup_cert (1685250904372 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082F02AtanValue.lo = N3.frac (842625452185) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G026082F02AtanValue.hi = N3.frac (421312726093) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685250904370 : Int) * 549755813888 = (842625452185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082F02AtanPositive.lo) = q11EdgeS002G026082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685250904372 : Int) * 274877906944 = (421312726093 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082F02AtanPositive.hi) = q11EdgeS002G026082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082F02 : EV := ⟨⟨((3473756995891 : Rat) / 1099511627776), ((3473756996025 : Rat) / 1099511627776)⟩, ⟨((3491587568809 : Rat) / 2199023255552), ((3491587568863 : Rat) / 2199023255552)⟩, ⟨((842625452185 : Rat) / 549755813888), ((421312726093 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G026082F02AtU_exact : edge q11EdgeS002G026082F02U q11EdgeS002G026082Y = q11EdgeS002G026082F02 := by
  refine q11Edge082_exact q11EdgeS002G026082F02U q11EdgeS002G026082Y q11EdgeS002G026082F02LogArgument q11EdgeS002G026082F02AtanArgument q11EdgeS002G026082F02LogValue q11EdgeS002G026082F02AtanValue q11EdgeS002G026082F02
    q11EdgeS002G026082F02LogArgument_exact q11EdgeS002G026082F02AtanArgument_exact q11EdgeS002G026082F02LogValue_exact q11EdgeS002G026082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F02U = N3.frac (24610743520182005615429) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (24610743520182005615429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24610743520182005615429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082F02LogValue.lo = N3.frac (3491587568809) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082F02LogValue.hi = N3.frac (3491587568863) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3491587568809 : Int) * (2199023255552 : Int) = (3491587568809 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.lo) = N3.frac (3491587568809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3491587568863 : Int) * (2199023255552 : Int) = (3491587568863 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.hi) = N3.frac (3491587568863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082F02AtanValue.lo = N3.frac (842625452185) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G026082F02AtanValue.hi = N3.frac (421312726093) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3491587568809 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1292564313257 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.lo) - (1 : Rat)) = N3.frac (1292564313257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24610743520182005615429 : Int) * (1292564313257 : Int) * (11068807158730405397910215720960000 : Int) = (31810968796908216807955903028442253 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.lo) - (1 : Rat))) = N3.frac (31810968796908216807955903028442253) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (842625452185 : Int) * (4323752796379064608558678016 : Int) = (1234147440525720685408984375 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.lo) = N3.frac (1234147440525720685408984375) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31810968796908216807955903028442253 : Int) * 4323752796379064608558678016 + (1234147440525720685408984375 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (34970386244654061762602903028442253 : Int) * 11068807158730405397910215720960000 * 4323752796379064608558678016 := rfl
  have hBridge57 : ((q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.lo)) = N3.frac (34970386244654061762602903028442253) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3491587568863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1292564313311 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.hi) - (1 : Rat)) = N3.frac (1292564313311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24610743520182005615429 : Int) * (1292564313311 : Int) * (11068807158730405397910215720960000 : Int) = (31810968798237196958045731331675419 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.hi) - (1 : Rat))) = N3.frac (31810968798237196958045731331675419) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (421312726093 : Int) * (2161876398189532304279339008 : Int) = (617073720263592665373671875 : Int) * 1006702146581156321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.hi) = N3.frac (617073720263592665373671875) (2161876398189532304279339008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31810968798237196958045731331675419 : Int) * 2161876398189532304279339008 + (617073720263592665373671875 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (34970386245986791404758931331675419 : Int) * 11068807158730405397910215720960000 * 2161876398189532304279339008 := rfl
  have hBridge77 : ((q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.hi)) = N3.frac (34970386245986791404758931331675419) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3473756995891 : Int) * 11068807158730405397910215720960000 ≤ (34970386244654061762602903028442253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6898978004396139323851299071459328 rfl
  have hInt80 : (34970386244654061762602903028442253 : Int) * 1099511627776 < ((3473756995891 : Int)+1) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4169829154334266074058916649500671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.lo))) = N3.frac (3473756995891) 1099511627776 := root129_rdn_cert (3473756995891 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3473756996025 : Int)-1) * 11068807158730405397910215720960000 < (34970386245986791404758931331675419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99364125552891260818280513798143 rfl
  have hInt84 : (34970386245986791404758931331675419 : Int) * 1099511627776 ≤ (3473756996025 : Int) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10969443033177514137091935207161856 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.hi))) = N3.frac (3473756996025) 1099511627776 := root129_rup_cert (3473756996025 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082F02.g.lo = N3.frac (3473756995891) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3473756995891 : Int) * 1099511627776 = (3473756995891 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.lo))) = q11EdgeS002G026082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082F02.g.hi = N3.frac (3473756996025) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3473756996025 : Int) * 1099511627776 = (3473756996025 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F02AtanValue.hi))) = q11EdgeS002G026082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082F02.l.lo = N3.frac (3491587568809) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3491587568809 : Int) * 2199023255552 = (3491587568809 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.lo) = q11EdgeS002G026082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082F02.l.hi = N3.frac (3491587568863) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3491587568863 : Int) * 2199023255552 = (3491587568863 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F02LogValue.hi) = q11EdgeS002G026082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082F02.a.lo = N3.frac (842625452185) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842625452185 : Int) * 549755813888 = (842625452185 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G026082F02AtanValue.lo = q11EdgeS002G026082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082F02.a.hi = N3.frac (421312726093) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (421312726093 : Int) * 274877906944 = (421312726093 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G026082F02AtanValue.hi = q11EdgeS002G026082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082F02_exact : edge (q11EdgeS002G026082X + frequencyEdge 2) q11EdgeS002G026082Y = q11EdgeS002G026082F02 := by
  rw [q11EdgeS002G026082F02U_exact]
  exact q11EdgeS002G026082F02AtU_exact

end Li2Lean.P0.Q11Data
end
