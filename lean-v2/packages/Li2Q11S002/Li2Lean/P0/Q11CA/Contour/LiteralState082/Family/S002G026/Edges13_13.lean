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
def q11EdgeS002G026082F04U : Rat := ((34677764985993568825429 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082F04LogArgument : Rat := ((1203426052595957589249188386617994362677034041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082F04AtanArgument : Rat := ((34677764985993568825429 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082F04U_exact : q11EdgeS002G026082X + frequencyEdge 4 = q11EdgeS002G026082F04U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 2 + (9 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (34677764985993568825429 : Int) * 5033510732905781605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G026082X + frequencyEdge 4) = N3.frac (34677764985993568825429) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082F04U = N3.frac (34677764985993568825429) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34677764985993568825429 : Int) * 5033510732905781605000 = (34677764985993568825429 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X + frequencyEdge 4) = q11EdgeS002G026082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082F04LogArgument_exact : q11EdgeS002G026082F04U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082F04LogArgument := by
  have hBridge1 : q11EdgeS002G026082F04U = N3.frac (34677764985993568825429) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34677764985993568825429 : Int) * (34677764985993568825429 : Int) * (25336230298277698684051810035956376025000000 : Int) = (1202547384423801542675285886617994362677034041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082F04U * q11EdgeS002G026082F04U) = N3.frac (1202547384423801542675285886617994362677034041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04U ^ 2) = (q11EdgeS002G026082F04U * q11EdgeS002G026082F04U) := pow_two q11EdgeS002G026082F04U
  have hBridge8 : (q11EdgeS002G026082F04U ^ 2) = N3.frac (1202547384423801542675285886617994362677034041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1202547384423801542675285886617994362677034041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (1203426052595957589249188386617994362677034041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082F04U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (1203426052595957589249188386617994362677034041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082F04LogArgument = N3.frac (1203426052595957589249188386617994362677034041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1203426052595957589249188386617994362677034041 : Int) * 25336230298277698684051810035956376025000000 = (1203426052595957589249188386617994362677034041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082F04U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082F04AtanArgument_exact : q11EdgeS002G026082F04U / q11EdgeS002G026082Y = q11EdgeS002G026082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G026082F04U = N3.frac (34677764985993568825429) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34677764985993568825429 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (34677764985993568825429 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082F04U / q11EdgeS002G026082Y) = N3.frac (34677764985993568825429) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082F04AtanArgument = N3.frac (34677764985993568825429) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34677764985993568825429 : Int) * 937373016550000000000 = (34677764985993568825429 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082F04U / q11EdgeS002G026082Y) = q11EdgeS002G026082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082F04LogK : Int := 6
def q11EdgeS002G026082F04LogDown : Rat := ((102001668721 : Rat) / 137438953472)
def q11EdgeS002G026082F04LogUp : Rat := ((816013349769 : Rat) / 1099511627776)
def q11EdgeS002G026082F04LogY : Rat := ((-35437284751 : Rat) / 239440622193)
theorem q11EdgeS002G026082F04LogK_exact : logRed q11EdgeS002G026082F04LogArgument = q11EdgeS002G026082F04LogK := by
  have hBridge1 : q11EdgeS002G026082F04LogArgument = N3.frac (1203426052595957589249188386617994362677034041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7934792998257642135094099639116281306416439 : Int) * 1203426052595957589249188386617994362677034041 + (376888609854022088227370314369710541671001877 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082F04LogArgument.num = (1203426052595957589249188386617994362677034041 : Int) ∧ q11EdgeS002G026082F04LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (-7934792998257642135094099639116281306416439) (376888609854022088227370314369710541671001877) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1203426052595957589249188386617994362677034041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1203426052595957589249188386617994362677034041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1203426052595957589249188386617994362677034041 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1203426052595957589249188386617994362677034041 : Int) * 1 * (810759369544886357889657921150604032800000000 : Int) = (1203426052595957589249188386617994362677034041 : Int) * 25336230298277698684051810035956376025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082F04LogArgument / pow2z (5 : Int)) = N3.frac (1203426052595957589249188386617994362677034041) (810759369544886357889657921150604032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (810759369544886357889657921150604032800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810759369544886357889657921150604032799999999 rfl
  have hInt41 : (4 : Int) * 810759369544886357889657921150604032800000000 < (1203426052595957589249188386617994362677034041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367240679608327336188933475251566956831102122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G026082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G026082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1203426052595957589249188386617994362677034041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G026082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G026082F04LogDown_exact : rdn (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK) = q11EdgeS002G026082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogArgument = N3.frac (1203426052595957589249188386617994362677034041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1621518739089772715779315842301208065600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203426052595957589249188386617994362677034041 : Int) * 1 * (1621518739089772715779315842301208065600000000 : Int) = (1203426052595957589249188386617994362677034041 : Int) * 25336230298277698684051810035956376025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK) = N3.frac (1203426052595957589249188386617994362677034041) (1621518739089772715779315842301208065600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1621518739089772715779315842301208065600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816013349768 : Int) * 1621518739089772715779315842301208065600000000 ≤ (1203426052595957589249188386617994362677034041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1598482319985809533746969956021910610873122816 rfl
  have hInt18 : (1203426052595957589249188386617994362677034041 : Int) * 1099511627776 < ((816013349768 : Int)+1) * 1621518739089772715779315842301208065600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23036419103963182032345886279297454726877183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK)) = N3.frac (816013349768) 1099511627776 := root129_rdn_cert (816013349768 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F04LogDown = N3.frac (102001668721) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816013349768 : Int) * 137438953472 = (102001668721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK)) = q11EdgeS002G026082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F04LogUp_exact : rup (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK) = q11EdgeS002G026082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogArgument = N3.frac (1203426052595957589249188386617994362677034041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1621518739089772715779315842301208065600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203426052595957589249188386617994362677034041 : Int) * 1 * (1621518739089772715779315842301208065600000000 : Int) = (1203426052595957589249188386617994362677034041 : Int) * 25336230298277698684051810035956376025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK) = N3.frac (1203426052595957589249188386617994362677034041) (1621518739089772715779315842301208065600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1621518739089772715779315842301208065600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816013349769 : Int)-1) * 1621518739089772715779315842301208065600000000 < (1203426052595957589249188386617994362677034041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1598482319985809533746969956021910610873122815 rfl
  have hInt18 : (1203426052595957589249188386617994362677034041 : Int) * 1099511627776 ≤ (816013349769 : Int) * 1621518739089772715779315842301208065600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23036419103963182032345886279297454726877184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK)) = N3.frac (816013349769) 1099511627776 := root129_rup_cert (816013349769 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F04LogUp = N3.frac (816013349769) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816013349769 : Int) * 1099511627776 = (816013349769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082F04LogArgument / pow2z q11EdgeS002G026082F04LogK)) = q11EdgeS002G026082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F04LogY_exact : logCoordinate q11EdgeS002G026082F04LogDown = q11EdgeS002G026082F04LogY := by
  have hBridge1 : q11EdgeS002G026082F04LogDown = N3.frac (102001668721) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102001668721 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35437284751 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082F04LogDown - (1 : Rat)) = N3.frac (-35437284751) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102001668721 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239440622193 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082F04LogDown + (1 : Rat)) = N3.frac (239440622193) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35437284751 : Int) * 137438953472 * (239440622193 : Int) = (-35437284751 : Int) * 137438953472 * (239440622193 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082F04LogDown - (1 : Rat)) / (q11EdgeS002G026082F04LogDown + (1 : Rat))) = N3.frac (-35437284751) (239440622193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082F04LogDown = ((q11EdgeS002G026082F04LogDown - (1 : Rat)) / (q11EdgeS002G026082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082F04LogDown = N3.frac (-35437284751) (239440622193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt23 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35437284751 : Int) * 239440622193 = (-35437284751 : Int) * 239440622193 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082F04LogDown = q11EdgeS002G026082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082F04LogH0 : Rat := ((21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628 : Rat) / 21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715)
def q11EdgeS002G026082F04LogH1 : Rat := ((127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913 : Rat) / 378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035)
def q11EdgeS002G026082F04LogH2 : Rat := ((1340118821524838143798969254969277817675224353020963584827944238177568 : Rat) / 6595611073922322267916604284560800240781828592208484360158865508883715)
def q11EdgeS002G026082F04LogH3 : Rat := ((3343938127723748127800816865016284697800500165 : Rat) / 23008556314186089553325354742354645081441128007)
def q11EdgeS002G026082F04LogH4 : Rat := ((6484365024975673935452 : Rat) / 57331811556170964129249)
def q11EdgeS002G026082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F04LogP1 : Rat := ((1255801150523457132001 : Rat) / 57331811556170964129249)
def q11EdgeS002G026082F04LogP2 : Rat := ((1577036529656038636959122571342712338264001 : Rat) / 3286936616312298507617907820336377868777304001)
def q11EdgeS002G026082F04LogP3 : Rat := ((1980444288359573443612258595996602739579602171661180534643396001 : Rat) / 188446030683494921940474408130308578308052245491670981718824728825249)
def q11EdgeS002G026082F04LogP4 : Rat := ((2487044215869561631270198242774915294603555534114285966981104378531521043958372528001 : Rat) / 10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001)
def q11EdgeS002G026082F04LogP5 : Rat := ((3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001 : Rat) / 619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249)
def q11EdgeS002G026082F04LogP6 : Rat := ((3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001 : Rat) / 35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001)
theorem q11EdgeS002G026082F04LogH6_exact : hsum (q11EdgeS002G026082F04LogY ^ 2) 6 0 = q11EdgeS002G026082F04LogH6 := by
  have hBridge1 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt2 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge6 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge8 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082F04LogH5_exact : hsum (q11EdgeS002G026082F04LogY ^ 2) 5 1 = q11EdgeS002G026082F04LogH5 := by
  have hBridge1 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt2 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge6 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge8 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1255801150523457132001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57331811556170964129249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH6)) = q11EdgeS002G026082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 5 0 q11EdgeS002G026082F04LogH6 q11EdgeS002G026082F04LogH5 q11EdgeS002G026082F04LogH6_exact hBridge32
theorem q11EdgeS002G026082F04LogH4_exact : hsum (q11EdgeS002G026082F04LogY ^ 2) 4 2 = q11EdgeS002G026082F04LogH4 := by
  have hBridge1 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt2 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge6 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge8 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogH4 = N3.frac (6484365024975673935452) (57331811556170964129249) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1255801150523457132001 : Int) * (1 : Int) * (57331811556170964129249 : Int) = (114163740956677921091 : Int) * 57331811556170964129249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH5) = N3.frac (114163740956677921091) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57331811556170964129249 + (114163740956677921091 : Int) * 9) * (57331811556170964129249 : Int) = (6484365024975673935452 : Int) * 9 * 57331811556170964129249 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH5)) = N3.frac (6484365024975673935452) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6484365024975673935452 : Int) * 57331811556170964129249 = (6484365024975673935452 : Int) * 57331811556170964129249 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH5)) = q11EdgeS002G026082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 4 1 q11EdgeS002G026082F04LogH5 q11EdgeS002G026082F04LogH4 q11EdgeS002G026082F04LogH5_exact hBridge32
theorem q11EdgeS002G026082F04LogH3_exact : hsum (q11EdgeS002G026082F04LogY ^ 2) 3 3 = q11EdgeS002G026082F04LogH3 := by
  have hBridge1 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt2 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge6 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge8 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogH3 = N3.frac (3343938127723748127800816865016284697800500165) (23008556314186089553325354742354645081441128007) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F04LogH4 = N3.frac (6484365024975673935452) (57331811556170964129249) := rfl
  have hInt19 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3286936616312298507617907820336377868777304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1255801150523457132001 : Int) * (6484365024975673935452 : Int) * (3286936616312298507617907820336377868777304001 : Int) = (8143073058778517168987006382843832717599452 : Int) * 57331811556170964129249 * 57331811556170964129249 := rfl
  have hBridge23 : ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH4) = N3.frac (8143073058778517168987006382843832717599452) (3286936616312298507617907820336377868777304001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3286936616312298507617907820336377868777304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23008556314186089553325354742354645081441128007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3286936616312298507617907820336377868777304001 + (8143073058778517168987006382843832717599452 : Int) * 7) * (23008556314186089553325354742354645081441128007 : Int) = (3343938127723748127800816865016284697800500165 : Int) * 7 * 3286936616312298507617907820336377868777304001 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH4)) = N3.frac (3343938127723748127800816865016284697800500165) (23008556314186089553325354742354645081441128007) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23008556314186089553325354742354645081441128007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23008556314186089553325354742354645081441128007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3343938127723748127800816865016284697800500165 : Int) * 23008556314186089553325354742354645081441128007 = (3343938127723748127800816865016284697800500165 : Int) * 23008556314186089553325354742354645081441128007 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH4)) = q11EdgeS002G026082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 3 2 q11EdgeS002G026082F04LogH4 q11EdgeS002G026082F04LogH3 q11EdgeS002G026082F04LogH4_exact hBridge32
theorem q11EdgeS002G026082F04LogH2_exact : hsum (q11EdgeS002G026082F04LogY ^ 2) 2 4 = q11EdgeS002G026082F04LogH2 := by
  have hBridge1 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt2 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge6 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge8 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogH2 = N3.frac (1340118821524838143798969254969277817675224353020963584827944238177568) (6595611073922322267916604284560800240781828592208484360158865508883715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F04LogH3 = N3.frac (3343938127723748127800816865016284697800500165) (23008556314186089553325354742354645081441128007) := rfl
  have hInt19 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23008556314186089553325354742354645081441128007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1319122214784464453583320856912160048156365718441696872031773101776743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1255801150523457132001 : Int) * (3343938127723748127800816865016284697800500165 : Int) * (1319122214784464453583320856912160048156365718441696872031773101776743 : Int) = (4199321348074738043129679611423553903771726915853342559234227280165 : Int) * 57331811556170964129249 * 23008556314186089553325354742354645081441128007 := rfl
  have hBridge23 : ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH3) = N3.frac (4199321348074738043129679611423553903771726915853342559234227280165) (1319122214784464453583320856912160048156365718441696872031773101776743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1319122214784464453583320856912160048156365718441696872031773101776743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6595611073922322267916604284560800240781828592208484360158865508883715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1319122214784464453583320856912160048156365718441696872031773101776743 + (4199321348074738043129679611423553903771726915853342559234227280165 : Int) * 5) * (6595611073922322267916604284560800240781828592208484360158865508883715 : Int) = (1340118821524838143798969254969277817675224353020963584827944238177568 : Int) * 5 * 1319122214784464453583320856912160048156365718441696872031773101776743 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH3)) = N3.frac (1340118821524838143798969254969277817675224353020963584827944238177568) (6595611073922322267916604284560800240781828592208484360158865508883715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6595611073922322267916604284560800240781828592208484360158865508883715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6595611073922322267916604284560800240781828592208484360158865508883715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1340118821524838143798969254969277817675224353020963584827944238177568 : Int) * 6595611073922322267916604284560800240781828592208484360158865508883715 = (1340118821524838143798969254969277817675224353020963584827944238177568 : Int) * 6595611073922322267916604284560800240781828592208484360158865508883715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH3)) = q11EdgeS002G026082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 2 3 q11EdgeS002G026082F04LogH3 q11EdgeS002G026082F04LogH2 q11EdgeS002G026082F04LogH3_exact hBridge32
theorem q11EdgeS002G026082F04LogH1_exact : hsum (q11EdgeS002G026082F04LogY ^ 2) 1 5 = q11EdgeS002G026082F04LogH1 := by
  have hBridge1 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt2 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge6 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge8 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogH1 = N3.frac (127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913) (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F04LogH2 = N3.frac (1340118821524838143798969254969277817675224353020963584827944238177568) (6595611073922322267916604284560800240781828592208484360158865508883715) := rfl
  have hInt19 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6595611073922322267916604284560800240781828592208484360158865508883715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1255801150523457132001 : Int) * (1340118821524838143798969254969277817675224353020963584827944238177568 : Int) * (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) = (1682922757909031249402562719543799167012230952838193169041639284782759166560382596253153568 : Int) * 57331811556170964129249 * 6595611073922322267916604284560800240781828592208484360158865508883715 := rfl
  have hBridge23 : ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH2) = N3.frac (1682922757909031249402562719543799167012230952838193169041639284782759166560382596253153568) (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 + (1682922757909031249402562719543799167012230952838193169041639284782759166560382596253153568 : Int) * 3) * (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) = (127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913 : Int) * 3 * 378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH2)) = N3.frac (127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913) (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913 : Int) * 378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 = (127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913 : Int) * 378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH2)) = q11EdgeS002G026082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 1 4 q11EdgeS002G026082F04LogH2 q11EdgeS002G026082F04LogH1 q11EdgeS002G026082F04LogH2_exact hBridge32
theorem q11EdgeS002G026082F04LogH0_exact : hsum (q11EdgeS002G026082F04LogY ^ 2) 0 6 = q11EdgeS002G026082F04LogH0 := by
  have hBridge1 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt2 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge6 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge8 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F04LogH0 = N3.frac (21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628) (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F04LogH1 = N3.frac (127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913) (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035) := rfl
  have hInt19 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1255801150523457132001 : Int) * (127729033153878690899474393774030574090319585214556023190791708155640688381975230465910246913 : Int) * (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) = (160402266789889660360044461344287680241075713767368680276354316650309827840599609761695239193235726798956743762913 : Int) * 57331811556170964129249 * 378138331187908978950215493163460324769922062785153490065250206612573787646244543608971280035 := rfl
  have hBridge23 : ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH1) = N3.frac (160402266789889660360044461344287680241075713767368680276354316650309827840599609761695239193235726798956743762913) (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 + (160402266789889660360044461344287680241075713767368680276354316650309827840599609761695239193235726798956743762913 : Int) * 1) * (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) = (21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628 : Int) * 1 * 21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH1)) = N3.frac (21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628) (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628 : Int) * 21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 = (21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628 : Int) * 21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F04LogY ^ 2) * q11EdgeS002G026082F04LogH1)) = q11EdgeS002G026082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 0 5 q11EdgeS002G026082F04LogH1 q11EdgeS002G026082F04LogH0 q11EdgeS002G026082F04LogH1_exact hBridge32
theorem q11EdgeS002G026082F04LogP0_exact : (q11EdgeS002G026082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F04LogP0 := by
  have hBridge1 : q11EdgeS002G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082F04LogP1_exact : (q11EdgeS002G026082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F04LogP1 := by
  have hBridge1 : q11EdgeS002G026082F04LogP1 = N3.frac (1255801150523457132001) (57331811556170964129249) := rfl
  have hBridge2 : q11EdgeS002G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt4 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge8 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge10 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1255801150523457132001 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 1 * 57331811556170964129249 := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogP0 * (q11EdgeS002G026082F04LogY ^ 2)) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1255801150523457132001 : Int) * 57331811556170964129249 = (1255801150523457132001 : Int) * 57331811556170964129249 := rfl
  have hBridge19 : (q11EdgeS002G026082F04LogP0 * (q11EdgeS002G026082F04LogY ^ 2)) = q11EdgeS002G026082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 0 q11EdgeS002G026082F04LogP0 q11EdgeS002G026082F04LogP1 q11EdgeS002G026082F04LogP0_exact hBridge19
theorem q11EdgeS002G026082F04LogP2_exact : (q11EdgeS002G026082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F04LogP2 := by
  have hBridge1 : q11EdgeS002G026082F04LogP2 = N3.frac (1577036529656038636959122571342712338264001) (3286936616312298507617907820336377868777304001) := rfl
  have hBridge2 : q11EdgeS002G026082F04LogP1 = N3.frac (1255801150523457132001) (57331811556170964129249) := rfl
  have hBridge3 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt4 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge8 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge10 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge9.trans hBridge8
  have hInt11 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3286936616312298507617907820336377868777304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1255801150523457132001 : Int) * (1255801150523457132001 : Int) * (3286936616312298507617907820336377868777304001 : Int) = (1577036529656038636959122571342712338264001 : Int) * 57331811556170964129249 * 57331811556170964129249 := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogP1 * (q11EdgeS002G026082F04LogY ^ 2)) = N3.frac (1577036529656038636959122571342712338264001) (3286936616312298507617907820336377868777304001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3286936616312298507617907820336377868777304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3286936616312298507617907820336377868777304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1577036529656038636959122571342712338264001 : Int) * 3286936616312298507617907820336377868777304001 = (1577036529656038636959122571342712338264001 : Int) * 3286936616312298507617907820336377868777304001 := rfl
  have hBridge19 : (q11EdgeS002G026082F04LogP1 * (q11EdgeS002G026082F04LogY ^ 2)) = q11EdgeS002G026082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 1 q11EdgeS002G026082F04LogP1 q11EdgeS002G026082F04LogP2 q11EdgeS002G026082F04LogP1_exact hBridge19
theorem q11EdgeS002G026082F04LogP3_exact : (q11EdgeS002G026082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F04LogP3 := by
  have hBridge1 : q11EdgeS002G026082F04LogP3 = N3.frac (1980444288359573443612258595996602739579602171661180534643396001) (188446030683494921940474408130308578308052245491670981718824728825249) := rfl
  have hBridge2 : q11EdgeS002G026082F04LogP2 = N3.frac (1577036529656038636959122571342712338264001) (3286936616312298507617907820336377868777304001) := rfl
  have hBridge3 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt4 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge8 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge10 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge9.trans hBridge8
  have hInt11 : (3286936616312298507617907820336377868777304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188446030683494921940474408130308578308052245491670981718824728825249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1577036529656038636959122571342712338264001 : Int) * (1255801150523457132001 : Int) * (188446030683494921940474408130308578308052245491670981718824728825249 : Int) = (1980444288359573443612258595996602739579602171661180534643396001 : Int) * 3286936616312298507617907820336377868777304001 * 57331811556170964129249 := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogP2 * (q11EdgeS002G026082F04LogY ^ 2)) = N3.frac (1980444288359573443612258595996602739579602171661180534643396001) (188446030683494921940474408130308578308052245491670981718824728825249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188446030683494921940474408130308578308052245491670981718824728825249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188446030683494921940474408130308578308052245491670981718824728825249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1980444288359573443612258595996602739579602171661180534643396001 : Int) * 188446030683494921940474408130308578308052245491670981718824728825249 = (1980444288359573443612258595996602739579602171661180534643396001 : Int) * 188446030683494921940474408130308578308052245491670981718824728825249 := rfl
  have hBridge19 : (q11EdgeS002G026082F04LogP2 * (q11EdgeS002G026082F04LogY ^ 2)) = q11EdgeS002G026082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 2 q11EdgeS002G026082F04LogP2 q11EdgeS002G026082F04LogP3 q11EdgeS002G026082F04LogP2_exact hBridge19
theorem q11EdgeS002G026082F04LogP4_exact : (q11EdgeS002G026082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F04LogP4 := by
  have hBridge1 : q11EdgeS002G026082F04LogP4 = N3.frac (2487044215869561631270198242774915294603555534114285966981104378531521043958372528001) (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001) := rfl
  have hBridge2 : q11EdgeS002G026082F04LogP3 = N3.frac (1980444288359573443612258595996602739579602171661180534643396001) (188446030683494921940474408130308578308052245491670981718824728825249) := rfl
  have hBridge3 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt4 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge8 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge10 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge9.trans hBridge8
  have hInt11 : (188446030683494921940474408130308578308052245491670981718824728825249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1980444288359573443612258595996602739579602171661180534643396001 : Int) * (1255801150523457132001 : Int) * (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 : Int) = (2487044215869561631270198242774915294603555534114285966981104378531521043958372528001 : Int) * 188446030683494921940474408130308578308052245491670981718824728825249 * 57331811556170964129249 := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogP3 * (q11EdgeS002G026082F04LogY ^ 2)) = N3.frac (2487044215869561631270198242774915294603555534114285966981104378531521043958372528001) (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2487044215869561631270198242774915294603555534114285966981104378531521043958372528001 : Int) * 10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 = (2487044215869561631270198242774915294603555534114285966981104378531521043958372528001 : Int) * 10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 := rfl
  have hBridge19 : (q11EdgeS002G026082F04LogP3 * (q11EdgeS002G026082F04LogY ^ 2)) = q11EdgeS002G026082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 3 q11EdgeS002G026082F04LogP3 q11EdgeS002G026082F04LogP4 q11EdgeS002G026082F04LogP3_exact hBridge19
theorem q11EdgeS002G026082F04LogP5_exact : (q11EdgeS002G026082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F04LogP5 := by
  have hBridge1 : q11EdgeS002G026082F04LogP5 = N3.frac (3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001) (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249) := rfl
  have hBridge2 : q11EdgeS002G026082F04LogP4 = N3.frac (2487044215869561631270198242774915294603555534114285966981104378531521043958372528001) (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001) := rfl
  have hBridge3 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt4 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge8 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge10 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge9.trans hBridge8
  have hInt11 : (10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2487044215869561631270198242774915294603555534114285966981104378531521043958372528001 : Int) * (1255801150523457132001 : Int) * (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 : Int) = (3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001 : Int) * 10803952319654542255720442661813152136283487508147242573292863046073536789892701245970608001 * 57331811556170964129249 := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogP4 * (q11EdgeS002G026082F04LogY ^ 2)) = N3.frac (3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001) (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001 : Int) * 619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 = (3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001 : Int) * 619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 := rfl
  have hBridge19 : (q11EdgeS002G026082F04LogP4 * (q11EdgeS002G026082F04LogY ^ 2)) = q11EdgeS002G026082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 4 q11EdgeS002G026082F04LogP4 q11EdgeS002G026082F04LogP5 q11EdgeS002G026082F04LogP4_exact hBridge19
theorem q11EdgeS002G026082F04LogP6_exact : (q11EdgeS002G026082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F04LogP6 := by
  have hBridge1 : q11EdgeS002G026082F04LogP6 = N3.frac (3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001) (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001) := rfl
  have hBridge2 : q11EdgeS002G026082F04LogP5 = N3.frac (3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001) (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249) := rfl
  have hBridge3 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hInt4 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge8 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge10 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge9.trans hBridge8
  have hInt11 : (619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3123232987691704778943747575822526868981400913728471720948528754867809320397858254438690133088951525660001 : Int) * (1255801150523457132001 : Int) * (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 : Int) = (3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001 : Int) * 619410158452290379925181034229211597328609453350093396533894304677027553349899685279499074560735721922738077521249 * 57331811556170964129249 := rfl
  have hBridge15 : (q11EdgeS002G026082F04LogP5 * (q11EdgeS002G026082F04LogY ^ 2)) = N3.frac (3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001) (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001 : Int) * 35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 = (3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001 : Int) * 35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 := rfl
  have hBridge19 : (q11EdgeS002G026082F04LogP5 * (q11EdgeS002G026082F04LogY ^ 2)) = q11EdgeS002G026082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04LogY ^ 2) 5 q11EdgeS002G026082F04LogP5 q11EdgeS002G026082F04LogP6 q11EdgeS002G026082F04LogP5_exact hBridge19
def q11EdgeS002G026082F04LogPositive : QI := ⟨((4244876199049 : Rat) / 1099511627776), ((4244876199125 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082F04LogPositive_exact : logPos q11EdgeS002G026082F04LogArgument q11EdgeS002G026082F04LogK = q11EdgeS002G026082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082F04LogArgument q11EdgeS002G026082F04LogK q11EdgeS002G026082F04LogDown q11EdgeS002G026082F04LogUp q11EdgeS002G026082F04LogY q11EdgeS002G026082F04LogH0 q11EdgeS002G026082F04LogP6 q11EdgeS002G026082F04LogPositive
    q11EdgeS002G026082F04LogDown_exact q11EdgeS002G026082F04LogUp_exact q11EdgeS002G026082F04LogY_exact q11EdgeS002G026082F04LogH0_exact q11EdgeS002G026082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F04LogDown = N3.frac (102001668721) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G026082F04LogUp = N3.frac (816013349769) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082F04LogY = N3.frac (-35437284751) (239440622193) := rfl
  have hBridge7 : q11EdgeS002G026082F04LogH0 = N3.frac (21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628) (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715) := rfl
  have hBridge8 : q11EdgeS002G026082F04LogP6 = N3.frac (3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001) (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102001668721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102001668720 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239440622193 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239440622192 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35437284751 : Int) * 1 < (0 : Int) * 239440622193 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35437284750 rfl
  have hBridge16 : q11EdgeS002G026082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082F04LogY) = N3.frac (35437284751) (239440622193) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35437284751) (239440622193))
  have hInt18 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35437284751 : Int) * (21839757812620052957741380659366693586742406581020637558962654980346274195087088594544162848818985994094789457006628 : Int) * (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 : Int) = (-773941716498693718036181076241861655958756180498644685384525156713499227233224483768425883918513770727817858473336548530329628 : Int) * 239440622193 * 21679355545830163297381336198022405906501330867253268878686300663695964367246488984782467609625750267295832713243715 := rfl
  have hBridge22 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0) = N3.frac (-773941716498693718036181076241861655958756180498644685384525156713499227233224483768425883918513770727817858473336548530329628) (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-773941716498693718036181076241861655958756180498644685384525156713499227233224483768425883918513770727817858473336548530329628 : Int) * (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 : Int) = (-1547883432997387436072362152483723311917512360997289370769050313426998454466448967536851767837027541455635716946673097060659256 : Int) * 1 * 5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) = N3.frac (-1547883432997387436072362152483723311917512360997289370769050313426998454466448967536851767837027541455635716946673097060659256) (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8502992982918154803429499536045364624782554606532102676610314621200698100223427937527555107361784280358326995404604092854159809400281375171627638193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35437284751 : Int) * (3922159579296057289166068307791921238123698799477031985421108135875612695899931888194299463758159243375963321443247482102792001 : Int) * (8502992982918154803429499536045364624782554606532102676610314621200698100223427937527555107361784280358326995404604092854159809400281375171627638193 : Int) = (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751 : Int) * 239440622193 * 35511906480364709596849905375927952973779276611604785634789200446056235245390293611779994625507802588465214961857297569230760595579912001 := rfl
  have hBridge32 : ((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) = N3.frac (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751) (8502992982918154803429499536045364624782554606532102676610314621200698100223427937527555107361784280358326995404604092854159809400281375171627638193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239440622193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35437284751 : Int) * (-35437284751 : Int) * (57331811556170964129249 : Int) = (1255801150523457132001 : Int) * 239440622193 * 239440622193 := rfl
  have hBridge37 : (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) = N3.frac (1255801150523457132001) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082F04LogY ^ 2) = (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogY) := pow_two q11EdgeS002G026082F04LogY
  have hBridge39 : (q11EdgeS002G026082F04LogY ^ 2) = N3.frac (1255801150523457132001) (57331811556170964129249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57331811556170964129249 - (1255801150523457132001 : Int) * 1) * (57331811556170964129249 : Int) = (56076010405647506997248 : Int) * 1 * 57331811556170964129249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2)) = N3.frac (56076010405647506997248) (57331811556170964129249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8502992982918154803429499536045364624782554606532102676610314621200698100223427937527555107361784280358326995404604092854159809400281375171627638193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57331811556170964129249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8316742660784523262506386258899012509206595840786319362341047994603634577191404951118649479098367059261300366424425672926552311291219271424604635136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56076010405647506997248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751 : Int) * 57331811556170964129249 * (8316742660784523262506386258899012509206595840786319362341047994603634577191404951118649479098367059261300366424425672926552311291219271424604635136 : Int) = (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751 : Int) * 8502992982918154803429499536045364624782554606532102676610314621200698100223427937527555107361784280358326995404604092854159809400281375171627638193 * (56076010405647506997248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))) = N3.frac (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751) (8316742660784523262506386258899012509206595840786319362341047994603634577191404951118649479098367059261300366424425672926552311291219271424604635136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8316742660784523262506386258899012509206595840786319362341047994603634577191404951118649479098367059261300366424425672926552311291219271424604635136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751 : Int) * (4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 : Int) = (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751 : Int) * 1 * 8316742660784523262506386258899012509206595840786319362341047994603634577191404951118649479098367059261300366424425672926552311291219271424604635136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2)))) = N3.frac (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751) (4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G026082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G026082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G026082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((816013349769 : Int) * 137438953472 - (102001668721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G026082F04LogUp - q11EdgeS002G026082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816013349768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102001668721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (816013349768 : Int) = (1 : Int) * 1099511627776 * (102001668721 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082F04LogUp - q11EdgeS002G026082F04LogDown) / q11EdgeS002G026082F04LogDown) = N3.frac (1) (816013349768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (145542996563729157093861759530732718911115427213760588840968339905563605100849586644576365884221423537072756412427449276214665447596337249930581114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1547883432997387436072362152483723311917512360997289370769050313426998454466448967536851767837027541455635716946673097060659256 : Int) * 4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 - (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751 : Int) * 5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995) * (145542996563729157093861759530732718911115427213760588840968339905563605100849586644576365884221423537072756412427449276214665447596337249930581114880 : Int) = (-43399563752610115783163244387355329752474176495993730223133078161727039964754171030093440067872135724882372998043630268479155345648799878586601550029 : Int) * 5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 * 4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) = N3.frac (-43399563752610115783163244387355329752474176495993730223133078161727039964754171030093440067872135724882372998043630268479155345648799878586601550029) (145542996563729157093861759530732718911115427213760588840968339905563605100849586644576365884221423537072756412427449276214665447596337249930581114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (145542996563729157093861759530732718911115427213760588840968339905563605100849586644576365884221423537072756412427449276214665447596337249930581114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13880061775563159665476013138840934649573843690277155765625795355373726377568205513436924541875974992472911492579216888066736740836747860901888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43399563752610115783163244387355329752474176495993730223133078161727039964754171030093440067872135724882372998043630268479155345648799878586601550029 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 145542996563729157093861759530732718911115427213760588840968339905563605100849586644576365884221423537072756412427449276214665447596337249930581114880) * (13880061775563159665476013138840934649573843690277155765625795355373726377568205513436924541875974992472911492579216888066736740836747860901888000000000000000000000 : Int) = (53586649184966843302086691184413896144916618703722764697005734653425888263597556781658602664523006972934520070858083459159356777803878310730766542928937993550547651 : Int) * 145542996563729157093861759530732718911115427213760588840968339905563605100849586644576365884221423537072756412427449276214665447596337249930581114880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) + ((q11EdgeS002G026082F04LogK : Rat) * L2.lo)) = N3.frac (53586649184966843302086691184413896144916618703722764697005734653425888263597556781658602664523006972934520070858083459159356777803878310730766542928937993550547651) (13880061775563159665476013138840934649573843690277155765625795355373726377568205513436924541875974992472911492579216888066736740836747860901888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1547883432997387436072362152483723311917512360997289370769050313426998454466448967536851767837027541455635716946673097060659256 : Int) * 4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 + (138990685850376746287787109950339024972753991318424432351702689656986885821196656523446485312164493707116722770916105309440416391562076751 : Int) * 5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995) * (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 : Int) = (-14466521247626922591212290715736744018650148249300316943614455965702617229588363007536558037076960584343619479515153224838342657995990243725752059153 : Int) * 5190918380636839426631779626840197926407476846637678989225771267380830555076656872711034953206659079875750244455118470846766995 * 4158371330392261631253193129449506254603297920393159681170523997301817288595702475559324739549183529630650183212212836463276155645609635712302317568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) = N3.frac (-14466521247626922591212290715736744018650148249300316943614455965702617229588363007536558037076960584343619479515153224838342657995990243725752059153) (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816013349768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14466521247626922591212290715736744018650148249300316943614455965702617229588363007536558037076960584343619479515153224838342657995990243725752059153 : Int) * 816013349768 + (1 : Int) * 48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960) * (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 : Int) = (-14466521247567469725396182702429578992165994292201417936077959862182427832378290637372899988966807171057391503308519094055946020203743860603466204433 : Int) * 48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 * 816013349768 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) + ((q11EdgeS002G026082F04LogUp - q11EdgeS002G026082F04LogDown) / q11EdgeS002G026082F04LogDown)) = N3.frac (-14466521247567469725396182702429578992165994292201417936077959862182427832378290637372899988966807171057391503308519094055946020203743860603466204433) (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4626687258521053221825337712946978216524614563425718588541931785124575459189401837812308180625324997490970497526405629355578913612249286967296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14466521247567469725396182702429578992165994292201417936077959862182427832378290637372899988966807171057391503308519094055946020203743860603466204433 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960) * (4626687258521053221825337712946978216524614563425718588541931785124575459189401837812308180625324997490970497526405629355578913612249286967296000000000000000000000 : Int) = (17862216395303905278241999855465215789765047960768441832149529245312034674312776761253758468854445690412379260432696620313281083104989624912317069835603042562871743 : Int) * 48514332187909719031287253176910906303705142404586862946989446635187868366949862214858788628073807845690918804142483092071555149198779083310193704960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) + ((q11EdgeS002G026082F04LogUp - q11EdgeS002G026082F04LogDown) / q11EdgeS002G026082F04LogDown)) + ((q11EdgeS002G026082F04LogK : Rat) * L2.hi)) = N3.frac (17862216395303905278241999855465215789765047960768441832149529245312034674312776761253758468854445690412379260432696620313281083104989624912317069835603042562871743) (4626687258521053221825337712946978216524614563425718588541931785124575459189401837812308180625324997490970497526405629355578913612249286967296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13880061775563159665476013138840934649573843690277155765625795355373726377568205513436924541875974992472911492579216888066736740836747860901888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244876199049 : Int) * 13880061775563159665476013138840934649573843690277155765625795355373726377568205513436924541875974992472911492579216888066736740836747860901888000000000000000000000 ≤ (53586649184966843302086691184413896144916618703722764697005734653425888263597556781658602664523006972934520070858083459159356777803878310730766542928937993550547651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6498275447135719555261766117862247091199519287661065008687797195768147148220291056587885394043616856258651918245645052268148309818559152132283983734037487263154176 rfl
  have hInt115 : (53586649184966843302086691184413896144916618703722764697005734653425888263597556781658602664523006972934520070858083459159356777803878310730766542928937993550547651 : Int) * 1099511627776 < ((4244876199049 : Int)+1) * 13880061775563159665476013138840934649573843690277155765625795355373726377568205513436924541875974992472911492579216888066736740836747860901888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7381786328427440110214247020978687558374324402616090756937998159605579229347914456849039147832358136214259574333571835798588431018188708769604016265962512736845823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) + ((q11EdgeS002G026082F04LogK : Rat) * L2.lo))) = N3.frac (4244876199049) 1099511627776 := root129_rdn_cert (4244876199049 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4626687258521053221825337712946978216524614563425718588541931785124575459189401837812308180625324997490970497526405629355578913612249286967296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244876199125 : Int)-1) * 4626687258521053221825337712946978216524614563425718588541931785124575459189401837812308180625324997490970497526405629355578913612249286967296000000000000000000000 < (17862216395303905278241999855465215789765047960768441832149529245312034674312776761253758468854445690412379260432696620313281083104989624912317069835603042562871743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463992894325464400052286049435127151557919839591216409059903748160139604814247609935746192807595289509319329442574457189576404818829354925866046881320967044333567 rfl
  have hInt119 : (17862216395303905278241999855465215789765047960768441832149529245312034674312776761253758468854445690412379260432696620313281083104989624912317069835603042562871743 : Int) * 1099511627776 ≤ (4244876199125 : Int) * 4626687258521053221825337712946978216524614563425718588541931785124575459189401837812308180625324997490970497526405629355578913612249286967296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3162694364195588821773051663511851064966694723834502179482028036964435854375154227876561987817729707981651168083831172166002508793419932041429953118679032955666432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) + ((q11EdgeS002G026082F04LogUp - q11EdgeS002G026082F04LogDown) / q11EdgeS002G026082F04LogDown)) + ((q11EdgeS002G026082F04LogK : Rat) * L2.hi))) = N3.frac (4244876199125) 1099511627776 := root129_rup_cert (4244876199125 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082F04LogPositive.lo = N3.frac (4244876199049) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G026082F04LogPositive.hi = N3.frac (4244876199125) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244876199049 : Int) * 1099511627776 = (4244876199049 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) + ((q11EdgeS002G026082F04LogK : Rat) * L2.lo))) = q11EdgeS002G026082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244876199125 : Int) * 1099511627776 = (4244876199125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082F04LogY * q11EdgeS002G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F04LogY) * q11EdgeS002G026082F04LogP6) / ((1 : Rat) - (q11EdgeS002G026082F04LogY ^ 2))))) + ((q11EdgeS002G026082F04LogUp - q11EdgeS002G026082F04LogDown) / q11EdgeS002G026082F04LogDown)) + ((q11EdgeS002G026082F04LogK : Rat) * L2.hi))) = q11EdgeS002G026082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082F04LogValue : QI := ⟨((4244876199049 : Rat) / 1099511627776), ((4244876199125 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082F04LogValue_exact : logI q11EdgeS002G026082F04LogArgument = q11EdgeS002G026082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082F04LogArgument q11EdgeS002G026082F04LogK q11EdgeS002G026082F04LogPositive q11EdgeS002G026082F04LogValue q11EdgeS002G026082F04LogK_exact q11EdgeS002G026082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F04LogArgument = N3.frac (1203426052595957589249188386617994362677034041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (1203426052595957589249188386617994362677034041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203426052595957589249188386617994362677034040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F04LogPositive.lo = N3.frac (4244876199049) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082F04LogPositive.hi = N3.frac (4244876199125) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082F04LogValue.lo = N3.frac (4244876199049) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082F04LogValue.hi = N3.frac (4244876199125) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244876199049 : Int) * 1099511627776 = (4244876199049 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082F04LogPositive.lo = q11EdgeS002G026082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4244876199125 : Int) * 1099511627776 = (4244876199125 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082F04LogPositive.hi = q11EdgeS002G026082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082F04AtanMagnitude : Rat := ((34677764985993568825429 : Rat) / 937373016550000000000)
def q11EdgeS002G026082F04AtanReduced : Rat := ((937373016550000000000 : Rat) / 34677764985993568825429)
def q11EdgeS002G026082F04AtanRatio : Rat := ((937373016550000000000 : Rat) / 34677764985993568825429)
def q11EdgeS002G026082F04AtanDown : Rat := ((29720846533 : Rat) / 1099511627776)
def q11EdgeS002G026082F04AtanUp : Rat := ((14860423267 : Rat) / 549755813888)
def q11EdgeS002G026082F04AtanIndex : Nat := 0
theorem q11EdgeS002G026082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082F04AtanArgument = q11EdgeS002G026082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082F04AtanArgument = N3.frac (34677764985993568825429) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (34677764985993568825429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34677764985993568825429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082F04AtanMagnitude = N3.frac (34677764985993568825429) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34677764985993568825429 : Int) * 937373016550000000000 = (34677764985993568825429 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082F04AtanArgument = q11EdgeS002G026082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082F04AtanMagnitude = q11EdgeS002G026082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G026082F04AtanMagnitude = N3.frac (34677764985993568825429) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (34677764985993568825429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33740391969443568825428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (34677764985993568825429 : Int) = (937373016550000000000 : Int) * 1 * (34677764985993568825429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082F04AtanMagnitude) = N3.frac (937373016550000000000) (34677764985993568825429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082F04AtanReduced = N3.frac (937373016550000000000) (34677764985993568825429) := rfl
  have hInt14 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 34677764985993568825429 = (937373016550000000000 : Int) * 34677764985993568825429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082F04AtanMagnitude) = q11EdgeS002G026082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082F04AtanIndex_exact : atIdx q11EdgeS002G026082F04AtanReduced = q11EdgeS002G026082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G026082F04AtanReduced = N3.frac (937373016550000000000) (34677764985993568825429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34677764985993568825429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34677764985993568825428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 34677764985993568825429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27178780853593568825428 rfl
  have hBridge13 : q11EdgeS002G026082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082F04AtanIndex]
theorem q11EdgeS002G026082F04AtanRatio_exact : (q11EdgeS002G026082F04AtanReduced - (q11EdgeS002G026082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082F04AtanReduced * ((q11EdgeS002G026082F04AtanIndex : Rat) / 4)) = q11EdgeS002G026082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G026082F04AtanReduced = N3.frac (937373016550000000000) (34677764985993568825429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 34677764985993568825429) * (34677764985993568825429 : Int) = (937373016550000000000 : Int) * 34677764985993568825429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082F04AtanReduced - ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (34677764985993568825429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34677764985993568825429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082F04AtanReduced * ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082F04AtanReduced * ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (34677764985993568825429 : Int) = (937373016550000000000 : Int) * 34677764985993568825429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F04AtanReduced - ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F04AtanReduced * ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (34677764985993568825429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082F04AtanRatio = N3.frac (937373016550000000000) (34677764985993568825429) := rfl
  have hInt35 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34677764985993568825429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 34677764985993568825429 = (937373016550000000000 : Int) * 34677764985993568825429 := rfl
  have hBridge38 : ((q11EdgeS002G026082F04AtanReduced - ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F04AtanReduced * ((q11EdgeS002G026082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082F04AtanDown_exact : rdn q11EdgeS002G026082F04AtanRatio = q11EdgeS002G026082F04AtanDown := by
  have hBridge1 : q11EdgeS002G026082F04AtanRatio = N3.frac (937373016550000000000) (34677764985993568825429) := rfl
  have hInt2 : 0 < (34677764985993568825429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29720846533 : Int) * 34677764985993568825429 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4034134107251623112343 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((29720846533 : Int)+1) * 34677764985993568825429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30643630878741945713085 rfl
  have hBridge5 : (rdn q11EdgeS002G026082F04AtanRatio) = N3.frac (29720846533) 1099511627776 := root129_rdn_cert (29720846533 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29720846533 : Int) * 1099511627776 = (29720846533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082F04AtanRatio) = q11EdgeS002G026082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082F04AtanUp_exact : rup q11EdgeS002G026082F04AtanRatio = q11EdgeS002G026082F04AtanUp := by
  have hBridge1 : q11EdgeS002G026082F04AtanRatio = N3.frac (937373016550000000000) (34677764985993568825429) := rfl
  have hInt2 : 0 < (34677764985993568825429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29720846534 : Int)-1) * 34677764985993568825429 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4034134107251623112342 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (29720846534 : Int) * 34677764985993568825429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30643630878741945713086 rfl
  have hBridge5 : (rup q11EdgeS002G026082F04AtanRatio) = N3.frac (29720846534) 1099511627776 := root129_rup_cert (29720846534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F04AtanUp = N3.frac (14860423267) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29720846534 : Int) * 549755813888 = (14860423267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082F04AtanRatio) = q11EdgeS002G026082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082F04AtanH0 : Rat := ((1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G026082F04AtanH1 : Rat := ((352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G026082F04AtanH2 : Rat := ((174826620083967984727468150568917420947891321027196222548092642388874881259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G026082F04AtanH3 : Rat := ((144606484577817780819003324878066901179463896269519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G026082F04AtanH4 : Rat := ((13290234057293177678687135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F04AtanP1 : Rat := ((883328718638138120089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082F04AtanP2 : Rat := ((780269625170894979457513092114722985367921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082F04AtanP3 : Rat := ((689234568194466984885944972674579841239373230656960960946264969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082F04AtanP4 : Rat := ((608820687964328948100597981637674543291475941206161332668775952015192215863735862241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082F04AtanP5 : Rat := ((537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082F04AtanP6 : Rat := ((475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082F04AtanH6_exact : hsum (-q11EdgeS002G026082F04AtanDown ^ 2) 6 0 = q11EdgeS002G026082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge8 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (-883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082F04AtanH5_exact : hsum (-q11EdgeS002G026082F04AtanDown ^ 2) 5 1 = q11EdgeS002G026082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge8 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (-883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-883328718638138120089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH6)) = q11EdgeS002G026082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F04AtanDown ^ 2) 5 0 q11EdgeS002G026082F04AtanH6 q11EdgeS002G026082F04AtanH5 q11EdgeS002G026082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_403925dd55082579 : q11EdgeS002G026082F04AtanH4 = N3.frac (13290234057293177678687135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanH4_exact : hsum (-q11EdgeS002G026082F04AtanDown ^ 2) 4 2 = q11EdgeS002G026082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge8 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (-883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F04AtanH4 = N3.frac (13290234057293177678687135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_403925dd55082579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-883328718638138120089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-883328718638138120089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH5) = N3.frac (-883328718638138120089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-883328718638138120089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290234057293177678687135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH5)) = N3.frac (13290234057293177678687135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290234057293177678687135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290234057293177678687135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH5)) = q11EdgeS002G026082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F04AtanDown ^ 2) 4 1 q11EdgeS002G026082F04AtanH5 q11EdgeS002G026082F04AtanH4 q11EdgeS002G026082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e42ce8b9a2020306 : q11EdgeS002G026082F04AtanH3 = N3.frac (144606484577817780819003324878066901179463896269519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanH3_exact : hsum (-q11EdgeS002G026082F04AtanDown ^ 2) 3 3 = q11EdgeS002G026082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge8 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (-883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F04AtanH3 = N3.frac (144606484577817780819003324878066901179463896269519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e42ce8b9a2020306
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F04AtanH4 = N3.frac (13290234057293177678687135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_403925dd55082579
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-883328718638138120089 : Int) * (13290234057293177678687135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-11739645420229726165924794406445395210489355015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH4) = N3.frac (-11739645420229726165924794406445395210489355015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-11739645420229726165924794406445395210489355015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144606484577817780819003324878066901179463896269519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH4)) = N3.frac (144606484577817780819003324878066901179463896269519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144606484577817780819003324878066901179463896269519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144606484577817780819003324878066901179463896269519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH4)) = q11EdgeS002G026082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F04AtanDown ^ 2) 3 2 q11EdgeS002G026082F04AtanH4 q11EdgeS002G026082F04AtanH3 q11EdgeS002G026082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_216433aba19eb1a5 : q11EdgeS002G026082F04AtanH2 = N3.frac (174826620083967984727468150568917420947891321027196222548092642388874881259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanH2_exact : hsum (-q11EdgeS002G026082F04AtanDown ^ 2) 2 4 = q11EdgeS002G026082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge8 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (-883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F04AtanH2 = N3.frac (174826620083967984727468150568917420947891321027196222548092642388874881259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_216433aba19eb1a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F04AtanH3 = N3.frac (144606484577817780819003324878066901179463896269519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e42ce8b9a2020306
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-883328718638138120089 : Int) * (144606484577817780819003324878066901179463896269519 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-18247865818412780255660400926302423805916952698010861189274307818895313 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH3) = N3.frac (-18247865818412780255660400926302423805916952698010861189274307818895313) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-18247865818412780255660400926302423805916952698010861189274307818895313 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174826620083967984727468150568917420947891321027196222548092642388874881259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH3)) = N3.frac (174826620083967984727468150568917420947891321027196222548092642388874881259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174826620083967984727468150568917420947891321027196222548092642388874881259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174826620083967984727468150568917420947891321027196222548092642388874881259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH3)) = q11EdgeS002G026082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F04AtanDown ^ 2) 2 3 q11EdgeS002G026082F04AtanH3 q11EdgeS002G026082F04AtanH2 q11EdgeS002G026082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e379b93dad97922d : q11EdgeS002G026082F04AtanH1 = N3.frac (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanH1_exact : hsum (-q11EdgeS002G026082F04AtanDown ^ 2) 1 5 = q11EdgeS002G026082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge8 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (-883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F04AtanH1 = N3.frac (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e379b93dad97922d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F04AtanH2 = N3.frac (174826620083967984727468150568917420947891321027196222548092642388874881259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_216433aba19eb1a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-883328718638138120089 : Int) * (174826620083967984727468150568917420947891321027196222548092642388874881259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-154429374302608022984255161929521184698437744245849318426823161045959218531563866776451357512051 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH2) = N3.frac (-154429374302608022984255161929521184698437744245849318426823161045959218531563866776451357512051) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-154429374302608022984255161929521184698437744245849318426823161045959218531563866776451357512051 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH2)) = N3.frac (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH2)) = q11EdgeS002G026082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F04AtanDown ^ 2) 1 4 q11EdgeS002G026082F04AtanH2 q11EdgeS002G026082F04AtanH1 q11EdgeS002G026082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_51f5a54fe6d16b93 : q11EdgeS002G026082F04AtanH0 = N3.frac (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanH0_exact : hsum (-q11EdgeS002G026082F04AtanDown ^ 2) 0 6 = q11EdgeS002G026082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge8 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (-883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F04AtanH0 = N3.frac (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51f5a54fe6d16b93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F04AtanH1 = N3.frac (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e379b93dad97922d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-883328718638138120089 : Int) * (352283431552647555572194326356046577724747808444601857722835042129620295535274126887012292987022989 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-311182072190846401518928588290581479191328147294072322375191185677160485674003828737934330933426281866470230673085726021 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH1) = N3.frac (-311182072190846401518928588290581479191328147294072322375191185677160485674003828737934330933426281866470230673085726021) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-311182072190846401518928588290581479191328147294072322375191185677160485674003828737934330933426281866470230673085726021 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH1)) = N3.frac (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F04AtanDown ^ 2)) * q11EdgeS002G026082F04AtanH1)) = q11EdgeS002G026082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F04AtanDown ^ 2) 0 5 q11EdgeS002G026082F04AtanH1 q11EdgeS002G026082F04AtanH0 q11EdgeS002G026082F04AtanH1_exact hBridge33
theorem q11EdgeS002G026082F04AtanP0_exact : (q11EdgeS002G026082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dcd4bf57bd601b1d : q11EdgeS002G026082F04AtanP1 = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanP1_exact : (q11EdgeS002G026082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G026082F04AtanP1 = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcd4bf57bd601b1d
  have hBridge2 : q11EdgeS002G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge10 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (883328718638138120089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04AtanP0 * (q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (883328718638138120089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (883328718638138120089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F04AtanP0 * (q11EdgeS002G026082F04AtanDown ^ 2)) = q11EdgeS002G026082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04AtanDown ^ 2) 0 q11EdgeS002G026082F04AtanP0 q11EdgeS002G026082F04AtanP1 q11EdgeS002G026082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aefbfb25ea5520be : q11EdgeS002G026082F04AtanP2 = N3.frac (780269625170894979457513092114722985367921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanP2_exact : (q11EdgeS002G026082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G026082F04AtanP2 = N3.frac (780269625170894979457513092114722985367921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aefbfb25ea5520be
  have hBridge2 : q11EdgeS002G026082F04AtanP1 = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcd4bf57bd601b1d
  have hBridge3 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge10 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (883328718638138120089 : Int) * (883328718638138120089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (780269625170894979457513092114722985367921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04AtanP1 * (q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (780269625170894979457513092114722985367921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (780269625170894979457513092114722985367921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (780269625170894979457513092114722985367921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F04AtanP1 * (q11EdgeS002G026082F04AtanDown ^ 2)) = q11EdgeS002G026082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04AtanDown ^ 2) 1 q11EdgeS002G026082F04AtanP1 q11EdgeS002G026082F04AtanP2 q11EdgeS002G026082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_20d4b1bb94ae59eb : q11EdgeS002G026082F04AtanP3 = N3.frac (689234568194466984885944972674579841239373230656960960946264969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanP3_exact : (q11EdgeS002G026082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G026082F04AtanP3 = N3.frac (689234568194466984885944972674579841239373230656960960946264969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20d4b1bb94ae59eb
  have hBridge2 : q11EdgeS002G026082F04AtanP2 = N3.frac (780269625170894979457513092114722985367921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aefbfb25ea5520be
  have hBridge3 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge10 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (780269625170894979457513092114722985367921 : Int) * (883328718638138120089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (689234568194466984885944972674579841239373230656960960946264969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04AtanP2 * (q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (689234568194466984885944972674579841239373230656960960946264969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (689234568194466984885944972674579841239373230656960960946264969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (689234568194466984885944972674579841239373230656960960946264969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F04AtanP2 * (q11EdgeS002G026082F04AtanDown ^ 2)) = q11EdgeS002G026082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04AtanDown ^ 2) 2 q11EdgeS002G026082F04AtanP2 q11EdgeS002G026082F04AtanP3 q11EdgeS002G026082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_453fcbb8d41aa041 : q11EdgeS002G026082F04AtanP4 = N3.frac (608820687964328948100597981637674543291475941206161332668775952015192215863735862241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanP4_exact : (q11EdgeS002G026082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G026082F04AtanP4 = N3.frac (608820687964328948100597981637674543291475941206161332668775952015192215863735862241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_453fcbb8d41aa041
  have hBridge2 : q11EdgeS002G026082F04AtanP3 = N3.frac (689234568194466984885944972674579841239373230656960960946264969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20d4b1bb94ae59eb
  have hBridge3 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge10 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (689234568194466984885944972674579841239373230656960960946264969 : Int) * (883328718638138120089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (608820687964328948100597981637674543291475941206161332668775952015192215863735862241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04AtanP3 * (q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (608820687964328948100597981637674543291475941206161332668775952015192215863735862241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (608820687964328948100597981637674543291475941206161332668775952015192215863735862241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (608820687964328948100597981637674543291475941206161332668775952015192215863735862241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F04AtanP3 * (q11EdgeS002G026082F04AtanDown ^ 2)) = q11EdgeS002G026082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04AtanDown ^ 2) 3 q11EdgeS002G026082F04AtanP3 q11EdgeS002G026082F04AtanP4 q11EdgeS002G026082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2923b7fd13287a52 : q11EdgeS002G026082F04AtanP5 = N3.frac (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanP5_exact : (q11EdgeS002G026082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G026082F04AtanP5 = N3.frac (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2923b7fd13287a52
  have hBridge2 : q11EdgeS002G026082F04AtanP4 = N3.frac (608820687964328948100597981637674543291475941206161332668775952015192215863735862241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_453fcbb8d41aa041
  have hBridge3 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge10 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (608820687964328948100597981637674543291475941206161332668775952015192215863735862241 : Int) * (883328718638138120089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04AtanP4 * (q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F04AtanP4 * (q11EdgeS002G026082F04AtanDown ^ 2)) = q11EdgeS002G026082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04AtanDown ^ 2) 4 q11EdgeS002G026082F04AtanP4 q11EdgeS002G026082F04AtanP5 q11EdgeS002G026082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dfafdefb92c077a4 : q11EdgeS002G026082F04AtanP6 = N3.frac (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanP6_exact : (q11EdgeS002G026082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G026082F04AtanP6 = N3.frac (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dfafdefb92c077a4
  have hBridge2 : q11EdgeS002G026082F04AtanP5 = N3.frac (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2923b7fd13287a52
  have hBridge3 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29720846533 : Int) * (29720846533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (883328718638138120089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F04AtanDown ^ 2) = (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanDown) := pow_two q11EdgeS002G026082F04AtanDown
  have hBridge10 : (q11EdgeS002G026082F04AtanDown ^ 2) = N3.frac (883328718638138120089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (537788798179920408744838293384713038085908318067115967186953064336104883890199093683237823556923218659449 : Int) * (883328718638138120089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F04AtanP5 * (q11EdgeS002G026082F04AtanDown ^ 2)) = N3.frac (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F04AtanP5 * (q11EdgeS002G026082F04AtanDown ^ 2)) = q11EdgeS002G026082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F04AtanDown ^ 2) 5 q11EdgeS002G026082F04AtanP5 q11EdgeS002G026082F04AtanP6 q11EdgeS002G026082F04AtanP5_exact hBridge19
def q11EdgeS002G026082F04AtanSeries : QI := ⟨((596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Rat) / (6435 * 2 ^ 520)), ((596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G026082F04AtanShifted : QI := ⟨((596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Rat) / (6435 * 2 ^ 520)), ((596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G026082F04AtanPositive : QI := ⟨((650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401 : Rat) / (122737884521484375 * 2 ^ 520)), ((650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G026082F04AtanValue : QI := ⟨((848697607603 : Rat) / 549755813888), ((212174401901 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_b65c770d576886f2 : q11EdgeS002G026082F04AtanSeries.lo = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_013df66a86899510 : q11EdgeS002G026082F04AtanSeries.hi = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanSeries_exact : atser q11EdgeS002G026082F04AtanRatio = q11EdgeS002G026082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082F04AtanRatio q11EdgeS002G026082F04AtanDown q11EdgeS002G026082F04AtanUp q11EdgeS002G026082F04AtanH0 q11EdgeS002G026082F04AtanP6 q11EdgeS002G026082F04AtanSeries
    q11EdgeS002G026082F04AtanDown_exact q11EdgeS002G026082F04AtanUp_exact q11EdgeS002G026082F04AtanH0_exact q11EdgeS002G026082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F04AtanDown = N3.frac (29720846533) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082F04AtanUp = N3.frac (14860423267) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082F04AtanH0 = N3.frac (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51f5a54fe6d16b93
  have hBridge7 : q11EdgeS002G026082F04AtanP6 = N3.frac (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dfafdefb92c077a4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29720846533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29720846533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (29720846533 : Int) * (1277902507580828905478161061553200296314013039303171566528801190301943412412662387512936515542734800278905599895836923495099 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (37980344311945684992646787893479032621758907118490459388971699701431788091967066085213361730617390202207758931698469988792699356641767 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanH0) = N3.frac (37980344311945684992646787893479032621758907118490459388971699701431788091967066085213361730617390202207758931698469988792699356641767) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29720846533 : Int) * (475044289994213360674071033236902033353130391438631178225938574076820286283588259642399635506600166338199625792637871556570961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14118718439295962750652242611174707565644035759085774335642091560022027881255651581392317026746801252329903653701018661776611359605328213 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanP6) = N3.frac (14118718439295962750652242611174707565644035759085774335642091560022027881255651581392317026746801252329903653701018661776611359605328213) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14118718439295962750652242611174707565644035759085774335642091560022027881255651581392317026746801252329903653701018661776611359605328213 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14118718439295962750652242611174707565644035759085774335642091560022027881255651581392317026746801252329903653701018661776611359605328213 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanP6) / (13 : Rat)) = N3.frac (14118718439295962750652242611174707565644035759085774335642091560022027881255651581392317026746801252329903653701018661776611359605328213) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((37980344311945684992646787893479032621758907118490459388971699701431788091967066085213361730617390202207758931698469988792699356641767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14118718439295962750652242611174707565644035759085774335642091560022027881255651581392317026746801252329903653701018661776611359605328213 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanH0) - ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanP6) / (13 : Rat))) = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((37980344311945684992646787893479032621758907118490459388971699701431788091967066085213361730617390202207758931698469988792699356641767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14118718439295962750652242611174707565644035759085774335642091560022027881255651581392317026746801252329903653701018661776611359605328213 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (596900445395341833112857187262870232799375938829739943882567348150236105790783452296100463620593544191369578184283941115326908060063063091561212660826725354331 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanH0) + ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanP6) / (13 : Rat))) = N3.frac (596900445395341833112857187262870232799375938829739943882567348150236105790783452296100463620593544191369578184283941115326908060063063091561212660826725354331) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14860423267 : Int) * 1099511627776 - (29720846533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082F04AtanUp - q11EdgeS002G026082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((596900445395341833112857187262870232799375938829739943882567348150236105790783452296100463620593544191369578184283941115326908060063063091561212660826725354331 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanH0) + ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F04AtanUp - q11EdgeS002G026082F04AtanDown)) = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082F04AtanSeries.lo = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b65c770d576886f2
  have hBridge52 : q11EdgeS002G026082F04AtanSeries.hi = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_013df66a86899510
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanH0) - ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanP6) / (13 : Rat))) = q11EdgeS002G026082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanH0) + ((q11EdgeS002G026082F04AtanDown * q11EdgeS002G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F04AtanUp - q11EdgeS002G026082F04AtanDown)) = q11EdgeS002G026082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef2c92890da209b9 : q11EdgeS002G026082F04AtanShifted.lo = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d90b20d5dcdc446c : q11EdgeS002G026082F04AtanShifted.hi = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanShifted_exact : atanS q11EdgeS002G026082F04AtanReduced = q11EdgeS002G026082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082F04AtanReduced q11EdgeS002G026082F04AtanRatio q11EdgeS002G026082F04AtanIndex q11EdgeS002G026082F04AtanSeries q11EdgeS002G026082F04AtanShifted
    q11EdgeS002G026082F04AtanIndex_exact q11EdgeS002G026082F04AtanRatio_exact q11EdgeS002G026082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F04AtanSeries.lo = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b65c770d576886f2
  have hBridge5 : q11EdgeS002G026082F04AtanSeries.hi = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_013df66a86899510
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082F04AtanSeries.lo) = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082F04AtanSeries.hi) = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082F04AtanShifted.lo = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2c92890da209b9
  have hBridge17 : q11EdgeS002G026082F04AtanShifted.hi = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d90b20d5dcdc446c
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082F04AtanSeries.lo) = q11EdgeS002G026082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082F04AtanSeries.hi) = q11EdgeS002G026082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_403145809730d7b3 : q11EdgeS002G026082F04AtanPositive.lo = N3.frac (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15cfe8c81cdbabd7 : q11EdgeS002G026082F04AtanPositive.hi = N3.frac (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F04AtanPositive_exact : atanP q11EdgeS002G026082F04AtanMagnitude = q11EdgeS002G026082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082F04AtanMagnitude q11EdgeS002G026082F04AtanReduced q11EdgeS002G026082F04AtanShifted q11EdgeS002G026082F04AtanPositive
    q11EdgeS002G026082F04AtanReduced_exact q11EdgeS002G026082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F04AtanMagnitude = N3.frac (34677764985993568825429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (34677764985993568825429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33740391969443568825428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082F04AtanShifted.lo = N3.frac (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2c92890da209b9
  have hBridge24 : q11EdgeS002G026082F04AtanShifted.hi = N3.frac (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d90b20d5dcdc446c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (596900445415430285034140597271810810973094964007232172930616437506014780825972719435405655386067713964583149018697427417093159678395270815057432776772702636891 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F04AtanShifted.hi) = N3.frac (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (596900445395341833098879656007967229676230218644676983392579752748741189198497781651678656018150449125791184327804607875520303442899054616402367414817450423461 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F04AtanShifted.lo) = N3.frac (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082F04AtanPositive.lo = N3.frac (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_403145809730d7b3
  have hBridge46 : q11EdgeS002G026082F04AtanPositive.hi = N3.frac (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15cfe8c81cdbabd7
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F04AtanShifted.hi) = q11EdgeS002G026082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F04AtanShifted.lo) = q11EdgeS002G026082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082F04AtanValue_exact : atanI q11EdgeS002G026082F04AtanArgument = q11EdgeS002G026082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082F04AtanArgument q11EdgeS002G026082F04AtanMagnitude q11EdgeS002G026082F04AtanPositive q11EdgeS002G026082F04AtanValue
    q11EdgeS002G026082F04AtanMagnitude_exact q11EdgeS002G026082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F04AtanArgument = N3.frac (34677764985993568825429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (34677764985993568825429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34677764985993568825429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F04AtanPositive.lo = N3.frac (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_403145809730d7b3
  have hBridge10 : q11EdgeS002G026082F04AtanPositive.hi = N3.frac (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15cfe8c81cdbabd7
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1697395215206 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 414226366121061199049748599617126192150406114553967470412123686367054178942178886260821536747806966842424051479529817526135321099087368552132300706508759908587535535676850176 rfl
  have hInt13 : (650368541185416979907429208315231336448998327731988669839921889569932552296453116729761876554355885088710388052380060662741941671508444434658024429934563005294122510448312401 : Int) * 1099511627776 < ((1697395215206 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7059005115172259620948914364585818739875716771774967994375912706918240655102728952655324134536898182895064767687163612750939818368081533831080794243931291412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G026082F04AtanPositive.lo) = N3.frac (1697395215206) 1099511627776 := root129_rdn_cert (1697395215206 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1697395215208 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 414226368730232096743409525545104349682601152675072203628309042300773935355657699361290909417727710377740531365578107181219224925478210171089195584649165923696921888300204031 rfl
  have hInt17 : (650368541185800136722876030932212742948606101979497235798342809467933822922542372419065740562893693632436615677464631923094459956210872575342672282715872013334832667463794607 : Int) * 1099511627776 ≤ (1697395215208 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7059002506001361927287988436607661207680678650670234778190556773198484241623915852185951464616154647578584881638873957667035991977239914874185916103525276303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G026082F04AtanPositive.hi) = N3.frac (1697395215208) 1099511627776 := root129_rup_cert (1697395215208 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082F04AtanValue.lo = N3.frac (848697607603) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G026082F04AtanValue.hi = N3.frac (212174401901) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697395215206 : Int) * 549755813888 = (848697607603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082F04AtanPositive.lo) = q11EdgeS002G026082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697395215208 : Int) * 137438953472 = (212174401901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082F04AtanPositive.hi) = q11EdgeS002G026082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082F04 : EV := ⟨⟨((3681714237351 : Rat) / 549755813888), ((3681714237483 : Rat) / 549755813888)⟩, ⟨((4244876199049 : Rat) / 2199023255552), ((4244876199125 : Rat) / 2199023255552)⟩, ⟨((848697607603 : Rat) / 549755813888), ((212174401901 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G026082F04AtU_exact : edge q11EdgeS002G026082F04U q11EdgeS002G026082Y = q11EdgeS002G026082F04 := by
  refine q11Edge082_exact q11EdgeS002G026082F04U q11EdgeS002G026082Y q11EdgeS002G026082F04LogArgument q11EdgeS002G026082F04AtanArgument q11EdgeS002G026082F04LogValue q11EdgeS002G026082F04AtanValue q11EdgeS002G026082F04
    q11EdgeS002G026082F04LogArgument_exact q11EdgeS002G026082F04AtanArgument_exact q11EdgeS002G026082F04LogValue_exact q11EdgeS002G026082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F04U = N3.frac (34677764985993568825429) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (34677764985993568825429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34677764985993568825429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082F04LogValue.lo = N3.frac (4244876199049) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082F04LogValue.hi = N3.frac (4244876199125) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244876199049 : Int) * (2199023255552 : Int) = (4244876199049 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.lo) = N3.frac (4244876199049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4244876199125 : Int) * (2199023255552 : Int) = (4244876199125 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.hi) = N3.frac (4244876199125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082F04AtanValue.lo = N3.frac (848697607603) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G026082F04AtanValue.hi = N3.frac (212174401901) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244876199049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045852943497 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045852943497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34677764985993568825429 : Int) * (2045852943497 : Int) * (11068807158730405397910215720960000 : Int) = (70945607570492145758615776593785213 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.lo) - (1 : Rat))) = N3.frac (70945607570492145758615776593785213) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (848697607603 : Int) * (4323752796379064608558678016 : Int) = (1243040994652488007546328125 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.lo) = N3.frac (1243040994652488007546328125) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70945607570492145758615776593785213 : Int) * 4323752796379064608558678016 + (1243040994652488007546328125 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (74127792516802515057934376593785213 : Int) * 11068807158730405397910215720960000 * 4323752796379064608558678016 := rfl
  have hBridge57 : ((q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.lo)) = N3.frac (74127792516802515057934376593785213) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4244876199125 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045852943573 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.hi) - (1 : Rat)) = N3.frac (2045852943573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34677764985993568825429 : Int) * (2045852943573 : Int) * (11068807158730405397910215720960000 : Int) = (70945607573127655897551287824517817 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.hi) - (1 : Rat))) = N3.frac (70945607573127655897551287824517817) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1080938199094766152139669504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (212174401901 : Int) * (1080938199094766152139669504 : Int) = (310760248663488163221171875 : Int) * 1006702146581156321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.hi) = N3.frac (310760248663488163221171875) (1080938199094766152139669504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080938199094766152139669504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70945607573127655897551287824517817 : Int) * 1080938199094766152139669504 + (310760248663488163221171875 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (74127792519441774688936087824517817 : Int) * 11068807158730405397910215720960000 * 1080938199094766152139669504 := rfl
  have hBridge77 : ((q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.hi)) = N3.frac (74127792519441774688936087824517817) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7363428474702 : Int) * 11068807158730405397910215720960000 ≤ (74127792516802515057934376593785213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10317740116050228288299819794956288 rfl
  have hInt80 : (74127792516802515057934376593785213 : Int) * 1099511627776 < ((7363428474702 : Int)+1) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751067042680177109610395926003711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.lo))) = N3.frac (7363428474702) 1099511627776 := root129_rdn_cert (7363428474702 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7363428474966 : Int)-1) * 11068807158730405397910215720960000 < (74127792519441774688936087824517817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118110376130237382218826217684991 rfl
  have hInt84 : (74127792519441774688936087824517817 : Int) * 1099511627776 ≤ (7363428474966 : Int) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9950696782600168015691389503275008 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.hi))) = N3.frac (7363428474966) 1099511627776 := root129_rup_cert (7363428474966 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082F04.g.lo = N3.frac (3681714237351) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7363428474702 : Int) * 549755813888 = (3681714237351 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.lo))) = q11EdgeS002G026082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082F04.g.hi = N3.frac (3681714237483) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7363428474966 : Int) * 549755813888 = (3681714237483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F04AtanValue.hi))) = q11EdgeS002G026082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082F04.l.lo = N3.frac (4244876199049) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244876199049 : Int) * 2199023255552 = (4244876199049 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.lo) = q11EdgeS002G026082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082F04.l.hi = N3.frac (4244876199125) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4244876199125 : Int) * 2199023255552 = (4244876199125 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F04LogValue.hi) = q11EdgeS002G026082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082F04.a.lo = N3.frac (848697607603) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848697607603 : Int) * 549755813888 = (848697607603 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G026082F04AtanValue.lo = q11EdgeS002G026082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082F04.a.hi = N3.frac (212174401901) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212174401901 : Int) * 137438953472 = (212174401901 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G026082F04AtanValue.hi = q11EdgeS002G026082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082F04_exact : edge (q11EdgeS002G026082X + frequencyEdge 4) q11EdgeS002G026082Y = q11EdgeS002G026082F04 := by
  rw [q11EdgeS002G026082F04U_exact]
  exact q11EdgeS002G026082F04AtU_exact

end Li2Lean.P0.Q11Data
end
