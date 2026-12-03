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
def q11EdgeS002G026082F00U : Rat := ((14543722054370442405429 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082F00LogArgument : Rat := ((212398519366937248253188840838072023608674041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082F00AtanArgument : Rat := ((14543722054370442405429 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082F00U_exact : q11EdgeS002G026082X + frequencyEdge 0 = q11EdgeS002G026082F00U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 2 + (1 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (14543722054370442405429 : Int) * 5033510732905781605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G026082X + frequencyEdge 0) = N3.frac (14543722054370442405429) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082F00U = N3.frac (14543722054370442405429) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14543722054370442405429 : Int) * 5033510732905781605000 = (14543722054370442405429 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X + frequencyEdge 0) = q11EdgeS002G026082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082F00LogArgument_exact : q11EdgeS002G026082F00U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082F00LogArgument := by
  have hBridge1 : q11EdgeS002G026082F00U = N3.frac (14543722054370442405429) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14543722054370442405429 : Int) * (14543722054370442405429 : Int) * (25336230298277698684051810035956376025000000 : Int) = (211519851194781201679286340838072023608674041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082F00U * q11EdgeS002G026082F00U) = N3.frac (211519851194781201679286340838072023608674041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00U ^ 2) = (q11EdgeS002G026082F00U * q11EdgeS002G026082F00U) := pow_two q11EdgeS002G026082F00U
  have hBridge8 : (q11EdgeS002G026082F00U ^ 2) = N3.frac (211519851194781201679286340838072023608674041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211519851194781201679286340838072023608674041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (212398519366937248253188840838072023608674041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082F00U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (212398519366937248253188840838072023608674041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082F00LogArgument = N3.frac (212398519366937248253188840838072023608674041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212398519366937248253188840838072023608674041 : Int) * 25336230298277698684051810035956376025000000 = (212398519366937248253188840838072023608674041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082F00U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082F00AtanArgument_exact : q11EdgeS002G026082F00U / q11EdgeS002G026082Y = q11EdgeS002G026082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G026082F00U = N3.frac (14543722054370442405429) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14543722054370442405429 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (14543722054370442405429 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082F00U / q11EdgeS002G026082Y) = N3.frac (14543722054370442405429) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082F00AtanArgument = N3.frac (14543722054370442405429) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14543722054370442405429 : Int) * 937373016550000000000 = (14543722054370442405429 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082F00U / q11EdgeS002G026082Y) = q11EdgeS002G026082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082F00LogK : Int := 3
def q11EdgeS002G026082F00LogDown : Rat := ((1152177331715 : Rat) / 1099511627776)
def q11EdgeS002G026082F00LogUp : Rat := ((288044332929 : Rat) / 274877906944)
def q11EdgeS002G026082F00LogY : Rat := ((52665703939 : Rat) / 2251688959491)
theorem q11EdgeS002G026082F00LogK_exact : logRed q11EdgeS002G026082F00LogArgument = q11EdgeS002G026082F00LogK := by
  have hBridge1 : q11EdgeS002G026082F00LogArgument = N3.frac (212398519366937248253188840838072023608674041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2599882567583687947469884638715718518856439 : Int) * 212398519366937248253188840838072023608674041 + (21795318458256380365847552776529426281754737 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082F00LogArgument.num = (212398519366937248253188840838072023608674041 : Int) ∧ q11EdgeS002G026082F00LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (-2599882567583687947469884638715718518856439) (21795318458256380365847552776529426281754737) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212398519366937248253188840838072023608674041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212398519366937248253188840838072023608674041 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212398519366937248253188840838072023608674041 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202689842386221589472414480287651008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212398519366937248253188840838072023608674041 : Int) * 1 * (202689842386221589472414480287651008200000000 : Int) = (212398519366937248253188840838072023608674041 : Int) * 25336230298277698684051810035956376025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082F00LogArgument / pow2z (3 : Int)) = N3.frac (212398519366937248253188840838072023608674041) (202689842386221589472414480287651008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202689842386221589472414480287651008200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202689842386221589472414480287651008199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212398519366937248253188840838072023608674041 : Int) * 3 ≤ (4 : Int) * 202689842386221589472414480287651008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173563811444074613130091398636387961973977877 rfl
  have hBridge42 : (q11EdgeS002G026082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (202689842386221589472414480287651008200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202689842386221589472414480287651008199999999 rfl
  have hInt45 : (2 : Int) * 202689842386221589472414480287651008200000000 ≤ (212398519366937248253188840838072023608674041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231815873328368565814737561938914054426022123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G026082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212398519366937248253188840838072023608674041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G026082F00LogDown_exact : rdn (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK) = q11EdgeS002G026082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogArgument = N3.frac (212398519366937248253188840838072023608674041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202689842386221589472414480287651008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212398519366937248253188840838072023608674041 : Int) * 1 * (202689842386221589472414480287651008200000000 : Int) = (212398519366937248253188840838072023608674041 : Int) * 25336230298277698684051810035956376025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK) = N3.frac (212398519366937248253188840838072023608674041) (202689842386221589472414480287651008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202689842386221589472414480287651008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1152177331715 : Int) * 202689842386221589472414480287651008200000000 ≤ (212398519366937248253188840838072023608674041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62735423457224476232950418493911389905762816 rfl
  have hInt18 : (212398519366937248253188840838072023608674041 : Int) * 1099511627776 < ((1152177331715 : Int)+1) * 202689842386221589472414480287651008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139954418928997113239464061793739618294237183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK)) = N3.frac (1152177331715) 1099511627776 := root129_rdn_cert (1152177331715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F00LogDown = N3.frac (1152177331715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152177331715 : Int) * 1099511627776 = (1152177331715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK)) = q11EdgeS002G026082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F00LogUp_exact : rup (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK) = q11EdgeS002G026082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogArgument = N3.frac (212398519366937248253188840838072023608674041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202689842386221589472414480287651008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212398519366937248253188840838072023608674041 : Int) * 1 * (202689842386221589472414480287651008200000000 : Int) = (212398519366937248253188840838072023608674041 : Int) * 25336230298277698684051810035956376025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK) = N3.frac (212398519366937248253188840838072023608674041) (202689842386221589472414480287651008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202689842386221589472414480287651008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1152177331716 : Int)-1) * 202689842386221589472414480287651008200000000 < (212398519366937248253188840838072023608674041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62735423457224476232950418493911389905762815 rfl
  have hInt18 : (212398519366937248253188840838072023608674041 : Int) * 1099511627776 ≤ (1152177331716 : Int) * 202689842386221589472414480287651008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139954418928997113239464061793739618294237184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK)) = N3.frac (1152177331716) 1099511627776 := root129_rup_cert (1152177331716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F00LogUp = N3.frac (288044332929) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152177331716 : Int) * 274877906944 = (288044332929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082F00LogArgument / pow2z q11EdgeS002G026082F00LogK)) = q11EdgeS002G026082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F00LogY_exact : logCoordinate q11EdgeS002G026082F00LogDown = q11EdgeS002G026082F00LogY := by
  have hBridge1 : q11EdgeS002G026082F00LogDown = N3.frac (1152177331715) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1152177331715 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (52665703939 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082F00LogDown - (1 : Rat)) = N3.frac (52665703939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1152177331715 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2251688959491 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082F00LogDown + (1 : Rat)) = N3.frac (2251688959491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52665703939 : Int) * 1099511627776 * (2251688959491 : Int) = (52665703939 : Int) * 1099511627776 * (2251688959491 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082F00LogDown - (1 : Rat)) / (q11EdgeS002G026082F00LogDown + (1 : Rat))) = N3.frac (52665703939) (2251688959491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082F00LogDown = ((q11EdgeS002G026082F00LogDown - (1 : Rat)) / (q11EdgeS002G026082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082F00LogDown = N3.frac (52665703939) (2251688959491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt23 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52665703939 : Int) * 2251688959491 = (52665703939 : Int) * 2251688959491 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082F00LogDown = q11EdgeS002G026082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082F00LogH0 : Rat := ((430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724 : Rat) / 429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795)
def q11EdgeS002G026082F00LogH1 : Rat := ((28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649 : Rat) / 84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195)
def q11EdgeS002G026082F00LogH2 : Rat := ((3346490566434165342560976378332165173728395966955963970086839431444446332704 : Rat) / 16725914218878310474901426626564904458355340792246856546217186460955022516595)
def q11EdgeS002G026082F00LogH3 : Rat := ((94295258956091325526099341996241473964118460140237 : Rat) / 659785951373827344671746418050510836592958993850399)
def q11EdgeS002G026082F00LogH4 : Rat := ((2066522146687881415918940 : Rat) / 18590378291076761542923297)
def q11EdgeS002G026082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F00LogP1 : Rat := ((2773676371390400115721 : Rat) / 5070103170293662238979081)
def q11EdgeS002G026082F00LogP2 : Rat := ((7693280613209416793574418907336970191349841 : Rat) / 25705946157421844597600509794175746880245155604561)
def q11EdgeS002G026082F00LogP3 : Rat := ((21338670655334807476699032510754566665128086114951516439594950361 : Rat) / 130331799108142679025205921765440813961210447731793687373120933461987188441)
def q11EdgeS002G026082F00LogP4 : Rat := ((59186566593583860085129255298543303242697366148589424833686887953545922458301650725281 : Rat) / 660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721)
def q11EdgeS002G026082F00LogP5 : Rat := ((164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601 : Rat) / 3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401)
def q11EdgeS002G026082F00LogP6 : Rat := ((455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321 : Rat) / 16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481)
theorem q11EdgeS002G026082F00LogH6_exact : hsum (q11EdgeS002G026082F00LogY ^ 2) 6 0 = q11EdgeS002G026082F00LogH6 := by
  have hBridge1 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt2 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge6 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge8 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082F00LogH5_exact : hsum (q11EdgeS002G026082F00LogY ^ 2) 5 1 = q11EdgeS002G026082F00LogH5 := by
  have hBridge1 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt2 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge6 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge8 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2773676371390400115721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5070103170293662238979081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH6)) = q11EdgeS002G026082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 5 0 q11EdgeS002G026082F00LogH6 q11EdgeS002G026082F00LogH5 q11EdgeS002G026082F00LogH6_exact hBridge32
theorem q11EdgeS002G026082F00LogH4_exact : hsum (q11EdgeS002G026082F00LogY ^ 2) 4 2 = q11EdgeS002G026082F00LogH4 := by
  have hBridge1 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt2 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge6 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge8 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogH4 = N3.frac (2066522146687881415918940) (18590378291076761542923297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55771134873230284628769891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2773676371390400115721 : Int) * (1 : Int) * (55771134873230284628769891 : Int) = (2773676371390400115721 : Int) * 5070103170293662238979081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH5) = N3.frac (2773676371390400115721) (55771134873230284628769891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55771134873230284628769891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18590378291076761542923297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55771134873230284628769891 + (2773676371390400115721 : Int) * 9) * (18590378291076761542923297 : Int) = (2066522146687881415918940 : Int) * 9 * 55771134873230284628769891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH5)) = N3.frac (2066522146687881415918940) (18590378291076761542923297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18590378291076761542923297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18590378291076761542923297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2066522146687881415918940 : Int) * 18590378291076761542923297 = (2066522146687881415918940 : Int) * 18590378291076761542923297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH5)) = q11EdgeS002G026082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 4 1 q11EdgeS002G026082F00LogH5 q11EdgeS002G026082F00LogH4 q11EdgeS002G026082F00LogH5_exact hBridge32
theorem q11EdgeS002G026082F00LogH3_exact : hsum (q11EdgeS002G026082F00LogY ^ 2) 3 3 = q11EdgeS002G026082F00LogH3 := by
  have hBridge1 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt2 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge6 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge8 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogH3 = N3.frac (94295258956091325526099341996241473964118460140237) (659785951373827344671746418050510836592958993850399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F00LogH4 = N3.frac (2066522146687881415918940) (18590378291076761542923297) := rfl
  have hInt19 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18590378291076761542923297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94255135910546763524535202578644405227565570550057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2773676371390400115721 : Int) * (2066522146687881415918940 : Int) * (94255135910546763524535202578644405227565570550057 : Int) = (5731863649223143080591345371009819507555655740 : Int) * 5070103170293662238979081 * 18590378291076761542923297 := rfl
  have hBridge23 : ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH4) = N3.frac (5731863649223143080591345371009819507555655740) (94255135910546763524535202578644405227565570550057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94255135910546763524535202578644405227565570550057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (659785951373827344671746418050510836592958993850399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94255135910546763524535202578644405227565570550057 + (5731863649223143080591345371009819507555655740 : Int) * 7) * (659785951373827344671746418050510836592958993850399 : Int) = (94295258956091325526099341996241473964118460140237 : Int) * 7 * 94255135910546763524535202578644405227565570550057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH4)) = N3.frac (94295258956091325526099341996241473964118460140237) (659785951373827344671746418050510836592958993850399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (659785951373827344671746418050510836592958993850399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (659785951373827344671746418050510836592958993850399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94295258956091325526099341996241473964118460140237 : Int) * 659785951373827344671746418050510836592958993850399 = (94295258956091325526099341996241473964118460140237 : Int) * 659785951373827344671746418050510836592958993850399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH4)) = q11EdgeS002G026082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 3 2 q11EdgeS002G026082F00LogH4 q11EdgeS002G026082F00LogH3 q11EdgeS002G026082F00LogH4_exact hBridge32
theorem q11EdgeS002G026082F00LogH2_exact : hsum (q11EdgeS002G026082F00LogY ^ 2) 2 4 = q11EdgeS002G026082F00LogH2 := by
  have hBridge1 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt2 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge6 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge8 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogH2 = N3.frac (3346490566434165342560976378332165173728395966955963970086839431444446332704) (16725914218878310474901426626564904458355340792246856546217186460955022516595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F00LogH3 = N3.frac (94295258956091325526099341996241473964118460140237) (659785951373827344671746418050510836592958993850399) := rfl
  have hInt19 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (659785951373827344671746418050510836592958993850399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3345182843775662094980285325312980891671068158449371309243437292191004503319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2773676371390400115721 : Int) * (94295258956091325526099341996241473964118460140237 : Int) * (3345182843775662094980285325312980891671068158449371309243437292191004503319 : Int) = (261544531700649516138210603836856411465561701318532168680427850688365877 : Int) * 5070103170293662238979081 * 659785951373827344671746418050510836592958993850399 := rfl
  have hBridge23 : ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH3) = N3.frac (261544531700649516138210603836856411465561701318532168680427850688365877) (3345182843775662094980285325312980891671068158449371309243437292191004503319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3345182843775662094980285325312980891671068158449371309243437292191004503319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16725914218878310474901426626564904458355340792246856546217186460955022516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3345182843775662094980285325312980891671068158449371309243437292191004503319 + (261544531700649516138210603836856411465561701318532168680427850688365877 : Int) * 5) * (16725914218878310474901426626564904458355340792246856546217186460955022516595 : Int) = (3346490566434165342560976378332165173728395966955963970086839431444446332704 : Int) * 5 * 3345182843775662094980285325312980891671068158449371309243437292191004503319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH3)) = N3.frac (3346490566434165342560976378332165173728395966955963970086839431444446332704) (16725914218878310474901426626564904458355340792246856546217186460955022516595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16725914218878310474901426626564904458355340792246856546217186460955022516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16725914218878310474901426626564904458355340792246856546217186460955022516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3346490566434165342560976378332165173728395966955963970086839431444446332704 : Int) * 16725914218878310474901426626564904458355340792246856546217186460955022516595 = (3346490566434165342560976378332165173728395966955963970086839431444446332704 : Int) * 16725914218878310474901426626564904458355340792246856546217186460955022516595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH3)) = q11EdgeS002G026082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 2 3 q11EdgeS002G026082F00LogH3 q11EdgeS002G026082F00LogH2 q11EdgeS002G026082F00LogH3_exact hBridge32
theorem q11EdgeS002G026082F00LogH1_exact : hsum (q11EdgeS002G026082F00LogY ^ 2) 1 5 = q11EdgeS002G026082F00LogH1 := by
  have hBridge1 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt2 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge6 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge8 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogH1 = N3.frac (28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649) (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F00LogH2 = N3.frac (3346490566434165342560976378332165173728395966955963970086839431444446332704) (16725914218878310474901426626564904458355340792246856546217186460955022516595) := rfl
  have hInt19 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16725914218878310474901426626564904458355340792246856546217186460955022516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2773676371390400115721 : Int) * (3346490566434165342560976378332165173728395966955963970086839431444446332704 : Int) * (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) = (9282081811199320442163633795332935716239186626077505915880535375101543888653747031654415666839584 : Int) * 5070103170293662238979081 * 16725914218878310474901426626564904458355340792246856546217186460955022516595 := rfl
  have hBridge23 : ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH2) = N3.frac (9282081811199320442163633795332935716239186626077505915880535375101543888653747031654415666839584) (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 + (9282081811199320442163633795332935716239186626077505915880535375101543888653747031654415666839584 : Int) * 3) * (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) = (28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649 : Int) * 3 * 84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH2)) = N3.frac (28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649) (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649 : Int) * 84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 = (28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649 : Int) * 84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH2)) = q11EdgeS002G026082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 1 4 q11EdgeS002G026082F00LogH2 q11EdgeS002G026082F00LogH1 q11EdgeS002G026082F00LogH2_exact hBridge32
theorem q11EdgeS002G026082F00LogH0_exact : hsum (q11EdgeS002G026082F00LogY ^ 2) 0 6 = q11EdgeS002G026082F00LogH0 := by
  have hBridge1 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt2 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge6 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge8 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F00LogH0 = N3.frac (430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724) (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F00LogH1 = N3.frac (28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649) (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195) := rfl
  have hInt19 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2773676371390400115721 : Int) * (28276652317542787720952090267102372660943355891846643904517853516778459828263289671395649162393622649 : Int) * (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) = (78430282395190027420044941561549563584268584892844620590815367387836915355087442060352604748106138439196113782522006564929 : Int) * 5070103170293662238979081 * 84802110707194765201529779899921119175681350115661699195805918944210074853123907773091984240180349195 := rfl
  have hBridge23 : ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH1) = N3.frac (78430282395190027420044941561549563584268584892844620590815367387836915355087442060352604748106138439196113782522006564929) (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 + (78430282395190027420044941561549563584268584892844620590815367387836915355087442060352604748106138439196113782522006564929 : Int) * 1) * (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) = (430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724 : Int) * 1 * 429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH1)) = N3.frac (430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724) (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724 : Int) * 429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 = (430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724 : Int) * 429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F00LogY ^ 2) * q11EdgeS002G026082F00LogH1)) = q11EdgeS002G026082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 0 5 q11EdgeS002G026082F00LogH1 q11EdgeS002G026082F00LogH0 q11EdgeS002G026082F00LogH1_exact hBridge32
theorem q11EdgeS002G026082F00LogP0_exact : (q11EdgeS002G026082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F00LogP0 := by
  have hBridge1 : q11EdgeS002G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082F00LogP1_exact : (q11EdgeS002G026082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F00LogP1 := by
  have hBridge1 : q11EdgeS002G026082F00LogP1 = N3.frac (2773676371390400115721) (5070103170293662238979081) := rfl
  have hBridge2 : q11EdgeS002G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt4 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge8 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge10 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2773676371390400115721 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 1 * 5070103170293662238979081 := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogP0 * (q11EdgeS002G026082F00LogY ^ 2)) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2773676371390400115721 : Int) * 5070103170293662238979081 = (2773676371390400115721 : Int) * 5070103170293662238979081 := rfl
  have hBridge19 : (q11EdgeS002G026082F00LogP0 * (q11EdgeS002G026082F00LogY ^ 2)) = q11EdgeS002G026082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 0 q11EdgeS002G026082F00LogP0 q11EdgeS002G026082F00LogP1 q11EdgeS002G026082F00LogP0_exact hBridge19
theorem q11EdgeS002G026082F00LogP2_exact : (q11EdgeS002G026082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F00LogP2 := by
  have hBridge1 : q11EdgeS002G026082F00LogP2 = N3.frac (7693280613209416793574418907336970191349841) (25705946157421844597600509794175746880245155604561) := rfl
  have hBridge2 : q11EdgeS002G026082F00LogP1 = N3.frac (2773676371390400115721) (5070103170293662238979081) := rfl
  have hBridge3 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt4 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge8 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge10 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge9.trans hBridge8
  have hInt11 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25705946157421844597600509794175746880245155604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2773676371390400115721 : Int) * (2773676371390400115721 : Int) * (25705946157421844597600509794175746880245155604561 : Int) = (7693280613209416793574418907336970191349841 : Int) * 5070103170293662238979081 * 5070103170293662238979081 := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogP1 * (q11EdgeS002G026082F00LogY ^ 2)) = N3.frac (7693280613209416793574418907336970191349841) (25705946157421844597600509794175746880245155604561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25705946157421844597600509794175746880245155604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25705946157421844597600509794175746880245155604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7693280613209416793574418907336970191349841 : Int) * 25705946157421844597600509794175746880245155604561 = (7693280613209416793574418907336970191349841 : Int) * 25705946157421844597600509794175746880245155604561 := rfl
  have hBridge19 : (q11EdgeS002G026082F00LogP1 * (q11EdgeS002G026082F00LogY ^ 2)) = q11EdgeS002G026082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 1 q11EdgeS002G026082F00LogP1 q11EdgeS002G026082F00LogP2 q11EdgeS002G026082F00LogP1_exact hBridge19
theorem q11EdgeS002G026082F00LogP3_exact : (q11EdgeS002G026082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F00LogP3 := by
  have hBridge1 : q11EdgeS002G026082F00LogP3 = N3.frac (21338670655334807476699032510754566665128086114951516439594950361) (130331799108142679025205921765440813961210447731793687373120933461987188441) := rfl
  have hBridge2 : q11EdgeS002G026082F00LogP2 = N3.frac (7693280613209416793574418907336970191349841) (25705946157421844597600509794175746880245155604561) := rfl
  have hBridge3 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt4 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge8 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge10 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge9.trans hBridge8
  have hInt11 : (25705946157421844597600509794175746880245155604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130331799108142679025205921765440813961210447731793687373120933461987188441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7693280613209416793574418907336970191349841 : Int) * (2773676371390400115721 : Int) * (130331799108142679025205921765440813961210447731793687373120933461987188441 : Int) = (21338670655334807476699032510754566665128086114951516439594950361 : Int) * 25705946157421844597600509794175746880245155604561 * 5070103170293662238979081 := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogP2 * (q11EdgeS002G026082F00LogY ^ 2)) = N3.frac (21338670655334807476699032510754566665128086114951516439594950361) (130331799108142679025205921765440813961210447731793687373120933461987188441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130331799108142679025205921765440813961210447731793687373120933461987188441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130331799108142679025205921765440813961210447731793687373120933461987188441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21338670655334807476699032510754566665128086114951516439594950361 : Int) * 130331799108142679025205921765440813961210447731793687373120933461987188441 = (21338670655334807476699032510754566665128086114951516439594950361 : Int) * 130331799108142679025205921765440813961210447731793687373120933461987188441 := rfl
  have hBridge19 : (q11EdgeS002G026082F00LogP2 * (q11EdgeS002G026082F00LogY ^ 2)) = q11EdgeS002G026082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 2 q11EdgeS002G026082F00LogP2 q11EdgeS002G026082F00LogP3 q11EdgeS002G026082F00LogP2_exact hBridge19
theorem q11EdgeS002G026082F00LogP4_exact : (q11EdgeS002G026082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F00LogP4 := by
  have hBridge1 : q11EdgeS002G026082F00LogP4 = N3.frac (59186566593583860085129255298543303242697366148589424833686887953545922458301650725281) (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721) := rfl
  have hBridge2 : q11EdgeS002G026082F00LogP3 = N3.frac (21338670655334807476699032510754566665128086114951516439594950361) (130331799108142679025205921765440813961210447731793687373120933461987188441) := rfl
  have hBridge3 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt4 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge8 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge10 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge9.trans hBridge8
  have hInt11 : (130331799108142679025205921765440813961210447731793687373120933461987188441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21338670655334807476699032510754566665128086114951516439594950361 : Int) * (2773676371390400115721 : Int) * (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 : Int) = (59186566593583860085129255298543303242697366148589424833686887953545922458301650725281 : Int) * 130331799108142679025205921765440813961210447731793687373120933461987188441 * 5070103170293662238979081 := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogP3 * (q11EdgeS002G026082F00LogY ^ 2)) = N3.frac (59186566593583860085129255298543303242697366148589424833686887953545922458301650725281) (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59186566593583860085129255298543303242697366148589424833686887953545922458301650725281 : Int) * 660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 = (59186566593583860085129255298543303242697366148589424833686887953545922458301650725281 : Int) * 660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 := rfl
  have hBridge19 : (q11EdgeS002G026082F00LogP3 * (q11EdgeS002G026082F00LogY ^ 2)) = q11EdgeS002G026082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 3 q11EdgeS002G026082F00LogP3 q11EdgeS002G026082F00LogP4 q11EdgeS002G026082F00LogP3_exact hBridge19
theorem q11EdgeS002G026082F00LogP5_exact : (q11EdgeS002G026082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F00LogP5 := by
  have hBridge1 : q11EdgeS002G026082F00LogP5 = N3.frac (164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601) (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401) := rfl
  have hBridge2 : q11EdgeS002G026082F00LogP4 = N3.frac (59186566593583860085129255298543303242697366148589424833686887953545922458301650725281) (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721) := rfl
  have hBridge3 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt4 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge8 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge10 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge9.trans hBridge8
  have hInt11 : (660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59186566593583860085129255298543303242697366148589424833686887953545922458301650725281 : Int) * (2773676371390400115721 : Int) * (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 : Int) = (164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601 : Int) * 660795667848270897674258025194190539031283247654506746980305861902935648206160320309807669404002721 * 5070103170293662238979081 := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogP4 * (q11EdgeS002G026082F00LogY ^ 2)) = N3.frac (164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601) (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601 : Int) * 3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 = (164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601 : Int) * 3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 := rfl
  have hBridge19 : (q11EdgeS002G026082F00LogP4 * (q11EdgeS002G026082F00LogY ^ 2)) = q11EdgeS002G026082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 4 q11EdgeS002G026082F00LogP4 q11EdgeS002G026082F00LogP5 q11EdgeS002G026082F00LogP4_exact hBridge19
theorem q11EdgeS002G026082F00LogP6_exact : (q11EdgeS002G026082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F00LogP6 := by
  have hBridge1 : q11EdgeS002G026082F00LogP6 = N3.frac (455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321) (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481) := rfl
  have hBridge2 : q11EdgeS002G026082F00LogP5 = N3.frac (164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601) (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401) := rfl
  have hBridge3 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hInt4 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge8 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge10 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge9.trans hBridge8
  have hInt11 : (3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164164381264347955372356875655748445104351220778956408934269145465263063022134210407015579275526025980242601 : Int) * (2773676371390400115721 : Int) * (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 : Int) = (455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321 : Int) * 3350302210473836092645001600448849842960314522956515980314655213504814743947218118330961109165856832546715937974689986079401 * 5070103170293662238979081 := rfl
  have hBridge15 : (q11EdgeS002G026082F00LogP5 * (q11EdgeS002G026082F00LogY ^ 2)) = N3.frac (455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321) (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321 : Int) * 16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 = (455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321 : Int) * 16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 := rfl
  have hBridge19 : (q11EdgeS002G026082F00LogP5 * (q11EdgeS002G026082F00LogY ^ 2)) = q11EdgeS002G026082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00LogY ^ 2) 5 q11EdgeS002G026082F00LogP5 q11EdgeS002G026082F00LogP6 q11EdgeS002G026082F00LogP5_exact hBridge19
def q11EdgeS002G026082F00LogPositive : QI := ⟨((2337813420213 : Rat) / 1099511627776), ((2337813420215 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082F00LogPositive_exact : logPos q11EdgeS002G026082F00LogArgument q11EdgeS002G026082F00LogK = q11EdgeS002G026082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082F00LogArgument q11EdgeS002G026082F00LogK q11EdgeS002G026082F00LogDown q11EdgeS002G026082F00LogUp q11EdgeS002G026082F00LogY q11EdgeS002G026082F00LogH0 q11EdgeS002G026082F00LogP6 q11EdgeS002G026082F00LogPositive
    q11EdgeS002G026082F00LogDown_exact q11EdgeS002G026082F00LogUp_exact q11EdgeS002G026082F00LogY_exact q11EdgeS002G026082F00LogH0_exact q11EdgeS002G026082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F00LogDown = N3.frac (1152177331715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082F00LogUp = N3.frac (288044332929) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G026082F00LogY = N3.frac (52665703939) (2251688959491) := rfl
  have hBridge7 : q11EdgeS002G026082F00LogH0 = N3.frac (430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724) (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795) := rfl
  have hBridge8 : q11EdgeS002G026082F00LogP6 = N3.frac (455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321) (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1152177331715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152177331714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2251688959491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2251688959490 rfl
  have hInt15 : (0 : Int) * 2251688959491 ≤ (52665703939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52665703939 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G026082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52665703939 : Int) * (430033880626537488583528583665830612743491299030979062094304901100505729055248079294533694947699732981934408153867736886754724 : Int) * (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 : Int) = (22648037040816491200424708859288626361271673303988060873566559219355910009597045518324307559175294226295911175348785788641773864693657836 : Int) * 2251688959491 * 429955450344142298556108538724269063179907030446086217473714085733117892139892991852473342342951626843495212040085214880189795 := rfl
  have hBridge21 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0) = N3.frac (22648037040816491200424708859288626361271673303988060873566559219355910009597045518324307559175294226295911175348785788641773864693657836) (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (22648037040816491200424708859288626361271673303988060873566559219355910009597045518324307559175294226295911175348785788641773864693657836 : Int) * (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 : Int) = (45296074081632982400849417718577252722543346607976121747133118438711820019194091036648615118350588452591822350697571577283547729387315672 : Int) * 1 * 968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) = N3.frac (45296074081632982400849417718577252722543346607976121747133118438711820019194091036648615118350588452591822350697571577283547729387315672) (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38248039486324110698278718326231393524142193335979473326721875320058805343853777027201635914107772163802679007899957012015802163209878338268584399597589588425171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52665703939 : Int) * (455338865336846821981336578654712460406443811087200138012727822740915231875775991586229516592695681516346225127114934890054030321 : Int) * (38248039486324110698278718326231393524142193335979473326721875320058805343853777027201635914107772163802679007899957012015802163209878338268584399597589588425171 : Int) = (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419 : Int) * 2251688959491 * 16986377858765260823764147285035027436571444708417604305039731558360542260268173557007685579550331908983467214571475193551014717737633189620044010481 := rfl
  have hBridge31 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) = N3.frac (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419) (38248039486324110698278718326231393524142193335979473326721875320058805343853777027201635914107772163802679007899957012015802163209878338268584399597589588425171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2251688959491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52665703939 : Int) * (52665703939 : Int) * (5070103170293662238979081 : Int) = (2773676371390400115721 : Int) * 2251688959491 * 2251688959491 := rfl
  have hBridge36 : (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) = N3.frac (2773676371390400115721) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G026082F00LogY ^ 2) = (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogY) := pow_two q11EdgeS002G026082F00LogY
  have hBridge38 : (q11EdgeS002G026082F00LogY ^ 2) = N3.frac (2773676371390400115721) (5070103170293662238979081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5070103170293662238979081 - (2773676371390400115721 : Int) * 1) * (5070103170293662238979081 : Int) = (5067329493922271838863360 : Int) * 1 * 5070103170293662238979081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2)) = N3.frac (5067329493922271838863360) (5070103170293662238979081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38248039486324110698278718326231393524142193335979473326721875320058805343853777027201635914107772163802679007899957012015802163209878338268584399597589588425171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5070103170293662238979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38227115319731840039430821782840774835413147743160591715911926815730146854870810806425664240298297656706050474319854938029845608083586831588408376711815375093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5067329493922271838863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419 : Int) * 5070103170293662238979081 * (38227115319731840039430821782840774835413147743160591715911926815730146854870810806425664240298297656706050474319854938029845608083586831588408376711815375093760 : Int) = (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419 : Int) * 38248039486324110698278718326231393524142193335979473326721875320058805343853777027201635914107772163802679007899957012015802163209878338268584399597589588425171 * (5067329493922271838863360 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))) = N3.frac (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419) (38227115319731840039430821782840774835413147743160591715911926815730146854870810806425664240298297656706050474319854938029845608083586831588408376711815375093760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38227115319731840039430821782840774835413147743160591715911926815730146854870810806425664240298297656706050474319854938029845608083586831588408376711815375093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419 : Int) * (19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 : Int) = (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419 : Int) * 1 * 38227115319731840039430821782840774835413147743160591715911926815730146854870810806425664240298297656706050474319854938029845608083586831588408376711815375093760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2)))) = N3.frac (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419) (19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G026082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G026082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G026082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G026082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288044332929 : Int) * 1099511627776 - (1152177331715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G026082F00LogUp - q11EdgeS002G026082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1152177331715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1152177331715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1152177331715 : Int) = (1 : Int) * 1099511627776 * (1152177331715 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G026082F00LogUp - q11EdgeS002G026082F00LogDown) / q11EdgeS002G026082F00LogDown) = N3.frac (1) (1152177331715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((45296074081632982400849417718577252722543346607976121747133118438711820019194091036648615118350588452591822350697571577283547729387315672 : Int) * 19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 - (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419 : Int) * 968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345) * (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) = (68859039645824098455533333044699701647761160297841696149390787614937790336776793725280905636313666074839284092548300137412229953583596269234748065805480733023113 : Int) * 968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 * 19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) = N3.frac (68859039645824098455533333044699701647761160297841696149390787614937790336776793725280905636313666074839284092548300137412229953583596269234748065805480733023113) (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G026082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((68859039645824098455533333044699701647761160297841696149390787614937790336776793725280905636313666074839284092548300137412229953583596269234748065805480733023113 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760) * (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 : Int) = (298429920845185478641573909784156707917779993030204259077382262008529950449315307971847329592356685127914721583668991815500067170982053217621329650012498212222500401059995929401 : Int) * 1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) + ((q11EdgeS002G026082F00LogK : Rat) * L2.lo)) = N3.frac (298429920845185478641573909784156707917779993030204259077382262008529950449315307971847329592356685127914721583668991815500067170982053217621329650012498212222500401059995929401) (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((45296074081632982400849417718577252722543346607976121747133118438711820019194091036648615118350588452591822350697571577283547729387315672 : Int) * 19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 + (23980741873750564234262109634940273346940029362557328181018263326261113103865153998764518710173998812663724881564877802144847076599515134419 : Int) * 968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345) * (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) = (68859039645824098459226367293257288539837525181622498244819552136771618876653606277525117054308899790649019973915095954562443585344587450765054515601806063723639 : Int) * 968125940612886090102645107242109887421086201123263532596663212347634594471710818236378640795015780724975438700179892876547709732146594345 * 19113557659865920019715410891420387417706573871580295857955963407865073427435405403212832120149148828353025237159927469014922804041793415794204188355907687546880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) = N3.frac (68859039645824098459226367293257288539837525181622498244819552136771618876653606277525117054308899790649019973915095954562443585344587450765054515601806063723639) (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1152177331715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((68859039645824098459226367293257288539837525181622498244819552136771618876653606277525117054308899790649019973915095954562443585344587450765054515601806063723639 : Int) * 1152177331715 + (1 : Int) * 1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760) * (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) = (68859039647101457333852901883669321569581942375763725359711214064387751522262892103946125549360055244505027413690126230541868984913449385976555226285316911555703 : Int) * 1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 * 1152177331715 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) + ((q11EdgeS002G026082F00LogUp - q11EdgeS002G026082F00LogDown) / q11EdgeS002G026082F00LogDown)) = N3.frac (68859039647101457333852901883669321569581942375763725359711214064387751522262892103946125549360055244505027413690126230541868984913449385976555226285316911555703) (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G026082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((68859039647101457333852901883669321569581942375763725359711214064387751522262892103946125549360055244505027413690126230541868984913449385976555226285316911555703 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760) * (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 : Int) = (298429920845307297077503666011497277170402124568007922207552191991076280856331482853389731084931755300969217160612988194635121555319840498856476585305075045716787049572856673479 : Int) * 1471743939809675841518086638639369831163406188111682781062609182405610653912526216047388073251484459783182943261314415114149055911218093016153722503404891941109760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) + ((q11EdgeS002G026082F00LogUp - q11EdgeS002G026082F00LogDown) / q11EdgeS002G026082F00LogDown)) + ((q11EdgeS002G026082F00LogK : Rat) * L2.hi)) = N3.frac (298429920845307297077503666011497277170402124568007922207552191991076280856331482853389731084931755300969217160612988194635121555319840498856476585305075045716787049572856673479) (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2337813420213 : Int) * 140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 ≤ (298429920845185478641573909784156707917779993030204259077382262008529950449315307971847329592356685127914721583668991815500067170982053217621329650012498212222500401059995929401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106906389426931181474498301081496681097468342298447857176174555376749941487427753345599134838756346437836189484253027139326202649275132723910686647367846374288960171627486642176 rfl
  have hInt114 : (298429920845185478641573909784156707917779993030204259077382262008529950449315307971847329592356685127914721583668991815500067170982053217621329650012498212222500401059995929401 : Int) * 1099511627776 < ((2337813420213 : Int)+1) * 140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33450050145372193914418347653489608037835745160323159999748714124517554041034295761703347122635527854841016866198863340157311746554839830883026207342245401711039828372513357823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) + ((q11EdgeS002G026082F00LogK : Rat) * L2.lo))) = N3.frac (2337813420213) 1099511627776 := root129_rdn_cert (2337813420213 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2337813420215 : Int)-1) * 140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 < (298429920845307297077503666011497277170402124568007922207552191991076280856331482853389731084931755300969217160612988194635121555319840498856476585305075045716787049572856673479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100490736636880439603683666819525995335455982988371930597714301029361501124735546903644036729938917905444697547234825725368701670331066815195870797508585500608046563239818952703 rfl
  have hInt118 : (298429920845307297077503666011497277170402124568007922207552191991076280856331482853389731084931755300969217160612988194635121555319840498856476585305075045716787049572856673479 : Int) * 1099511627776 ≤ (2337813420215 : Int) * 140356439572303375388916648734986289135304087458771017175923269501267495528462049107302481961391874292677206350451890479483514395829972554793712854710091776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39865702935422935785232981915460293799848104470399086578208968471905994403726502203658445231452956387232508803217064754114812725498905739597842057201506275391953436760181047296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) + ((q11EdgeS002G026082F00LogUp - q11EdgeS002G026082F00LogDown) / q11EdgeS002G026082F00LogDown)) + ((q11EdgeS002G026082F00LogK : Rat) * L2.hi))) = N3.frac (2337813420215) 1099511627776 := root129_rup_cert (2337813420215 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G026082F00LogPositive.lo = N3.frac (2337813420213) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G026082F00LogPositive.hi = N3.frac (2337813420215) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2337813420213 : Int) * 1099511627776 = (2337813420213 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) + ((q11EdgeS002G026082F00LogK : Rat) * L2.lo))) = q11EdgeS002G026082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2337813420215 : Int) * 1099511627776 = (2337813420215 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082F00LogY * q11EdgeS002G026082F00LogP6) / ((1 : Rat) - (q11EdgeS002G026082F00LogY ^ 2))))) + ((q11EdgeS002G026082F00LogUp - q11EdgeS002G026082F00LogDown) / q11EdgeS002G026082F00LogDown)) + ((q11EdgeS002G026082F00LogK : Rat) * L2.hi))) = q11EdgeS002G026082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G026082F00LogValue : QI := ⟨((2337813420213 : Rat) / 1099511627776), ((2337813420215 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082F00LogValue_exact : logI q11EdgeS002G026082F00LogArgument = q11EdgeS002G026082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082F00LogArgument q11EdgeS002G026082F00LogK q11EdgeS002G026082F00LogPositive q11EdgeS002G026082F00LogValue q11EdgeS002G026082F00LogK_exact q11EdgeS002G026082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F00LogArgument = N3.frac (212398519366937248253188840838072023608674041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (212398519366937248253188840838072023608674041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212398519366937248253188840838072023608674040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F00LogPositive.lo = N3.frac (2337813420213) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082F00LogPositive.hi = N3.frac (2337813420215) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082F00LogValue.lo = N3.frac (2337813420213) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082F00LogValue.hi = N3.frac (2337813420215) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2337813420213 : Int) * 1099511627776 = (2337813420213 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082F00LogPositive.lo = q11EdgeS002G026082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2337813420215 : Int) * 1099511627776 = (2337813420215 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082F00LogPositive.hi = q11EdgeS002G026082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082F00AtanMagnitude : Rat := ((14543722054370442405429 : Rat) / 937373016550000000000)
def q11EdgeS002G026082F00AtanReduced : Rat := ((937373016550000000000 : Rat) / 14543722054370442405429)
def q11EdgeS002G026082F00AtanRatio : Rat := ((937373016550000000000 : Rat) / 14543722054370442405429)
def q11EdgeS002G026082F00AtanDown : Rat := ((35432901131 : Rat) / 549755813888)
def q11EdgeS002G026082F00AtanUp : Rat := ((70865802263 : Rat) / 1099511627776)
def q11EdgeS002G026082F00AtanIndex : Nat := 0
theorem q11EdgeS002G026082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082F00AtanArgument = q11EdgeS002G026082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082F00AtanArgument = N3.frac (14543722054370442405429) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (14543722054370442405429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14543722054370442405429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082F00AtanMagnitude = N3.frac (14543722054370442405429) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14543722054370442405429 : Int) * 937373016550000000000 = (14543722054370442405429 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082F00AtanArgument = q11EdgeS002G026082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082F00AtanMagnitude = q11EdgeS002G026082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G026082F00AtanMagnitude = N3.frac (14543722054370442405429) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (14543722054370442405429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13606349037820442405428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (14543722054370442405429 : Int) = (937373016550000000000 : Int) * 1 * (14543722054370442405429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082F00AtanMagnitude) = N3.frac (937373016550000000000) (14543722054370442405429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082F00AtanReduced = N3.frac (937373016550000000000) (14543722054370442405429) := rfl
  have hInt14 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 14543722054370442405429 = (937373016550000000000 : Int) * 14543722054370442405429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082F00AtanMagnitude) = q11EdgeS002G026082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082F00AtanIndex_exact : atIdx q11EdgeS002G026082F00AtanReduced = q11EdgeS002G026082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G026082F00AtanReduced = N3.frac (937373016550000000000) (14543722054370442405429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14543722054370442405429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14543722054370442405428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 14543722054370442405429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7044737921970442405428 rfl
  have hBridge13 : q11EdgeS002G026082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082F00AtanIndex]
theorem q11EdgeS002G026082F00AtanRatio_exact : (q11EdgeS002G026082F00AtanReduced - (q11EdgeS002G026082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082F00AtanReduced * ((q11EdgeS002G026082F00AtanIndex : Rat) / 4)) = q11EdgeS002G026082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G026082F00AtanReduced = N3.frac (937373016550000000000) (14543722054370442405429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 14543722054370442405429) * (14543722054370442405429 : Int) = (937373016550000000000 : Int) * 14543722054370442405429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082F00AtanReduced - ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (14543722054370442405429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14543722054370442405429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082F00AtanReduced * ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082F00AtanReduced * ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (14543722054370442405429 : Int) = (937373016550000000000 : Int) * 14543722054370442405429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F00AtanReduced - ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F00AtanReduced * ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (14543722054370442405429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082F00AtanRatio = N3.frac (937373016550000000000) (14543722054370442405429) := rfl
  have hInt35 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14543722054370442405429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 14543722054370442405429 = (937373016550000000000 : Int) * 14543722054370442405429 := rfl
  have hBridge38 : ((q11EdgeS002G026082F00AtanReduced - ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F00AtanReduced * ((q11EdgeS002G026082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082F00AtanDown_exact : rdn q11EdgeS002G026082F00AtanRatio = q11EdgeS002G026082F00AtanDown := by
  have hBridge1 : q11EdgeS002G026082F00AtanRatio = N3.frac (937373016550000000000) (14543722054370442405429) := rfl
  have hInt2 : 0 < (14543722054370442405429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70865802262 : Int) * 14543722054370442405429 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685703292208850719602 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((70865802262 : Int)+1) * 14543722054370442405429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12858018762161591685826 rfl
  have hBridge5 : (rdn q11EdgeS002G026082F00AtanRatio) = N3.frac (70865802262) 1099511627776 := root129_rdn_cert (70865802262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70865802262 : Int) * 549755813888 = (35432901131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082F00AtanRatio) = q11EdgeS002G026082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082F00AtanUp_exact : rup q11EdgeS002G026082F00AtanRatio = q11EdgeS002G026082F00AtanUp := by
  have hBridge1 : q11EdgeS002G026082F00AtanRatio = N3.frac (937373016550000000000) (14543722054370442405429) := rfl
  have hInt2 : 0 < (14543722054370442405429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70865802263 : Int)-1) * 14543722054370442405429 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1685703292208850719601 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (70865802263 : Int) * 14543722054370442405429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12858018762161591685827 rfl
  have hBridge5 : (rup q11EdgeS002G026082F00AtanRatio) = N3.frac (70865802263) 1099511627776 := root129_rup_cert (70865802263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F00AtanUp = N3.frac (70865802263) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70865802263 : Int) * 1099511627776 = (70865802263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082F00AtanRatio) = q11EdgeS002G026082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082F00AtanH0 : Rat := ((8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G026082F00AtanH1 : Rat := ((9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G026082F00AtanH2 : Rat := ((19075056399776731002023141655185877052094229001104791565861218923664824717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G026082F00AtanH3 : Rat := ((9013923134067684255604484412309667899661702568719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G026082F00AtanH4 : Rat := ((3313246589597197240729535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G026082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F00AtanP1 : Rat := ((1255490482559221079161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G026082F00AtanP2 : Rat := ((1576256351796785808753536306581993428463921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G026082F00AtanP3 : Rat := ((1978974847754383959168916538097449435664777208296126156173450281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G026082F00AtanP4 : Rat := ((2484584086579712584503733618948927422075394970860404978407008920006841130437598694241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G026082F00AtanP5 : Rat := ((3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G026082F00AtanP6 : Rat := ((3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G026082F00AtanH6_exact : hsum (-q11EdgeS002G026082F00AtanDown ^ 2) 6 0 = q11EdgeS002G026082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge8 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (-1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082F00AtanH5_exact : hsum (-q11EdgeS002G026082F00AtanDown ^ 2) 5 1 = q11EdgeS002G026082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge8 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (-1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1255490482559221079161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH6)) = q11EdgeS002G026082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F00AtanDown ^ 2) 5 0 q11EdgeS002G026082F00AtanH6 q11EdgeS002G026082F00AtanH5 q11EdgeS002G026082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e7fec9d43d619001 : q11EdgeS002G026082F00AtanH4 = N3.frac (3313246589597197240729535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanH4_exact : hsum (-q11EdgeS002G026082F00AtanDown ^ 2) 4 2 = q11EdgeS002G026082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge8 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (-1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F00AtanH4 = N3.frac (3313246589597197240729535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e7fec9d43d619001
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1255490482559221079161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1255490482559221079161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH5) = N3.frac (-1255490482559221079161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1255490482559221079161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313246589597197240729535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH5)) = N3.frac (3313246589597197240729535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313246589597197240729535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313246589597197240729535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH5)) = q11EdgeS002G026082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F00AtanDown ^ 2) 4 1 q11EdgeS002G026082F00AtanH5 q11EdgeS002G026082F00AtanH4 q11EdgeS002G026082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b81c56fa0d7b2926 : q11EdgeS002G026082F00AtanH3 = N3.frac (9013923134067684255604484412309667899661702568719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanH3_exact : hsum (-q11EdgeS002G026082F00AtanDown ^ 2) 3 3 = q11EdgeS002G026082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge8 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (-1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F00AtanH3 = N3.frac (9013923134067684255604484412309667899661702568719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b81c56fa0d7b2926
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F00AtanH4 = N3.frac (3313246589597197240729535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e7fec9d43d619001
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1255490482559221079161 : Int) * (3313246589597197240729535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4159749559611078682973641446047612065625720135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH4) = N3.frac (-4159749559611078682973641446047612065625720135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4159749559611078682973641446047612065625720135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9013923134067684255604484412309667899661702568719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH4)) = N3.frac (9013923134067684255604484412309667899661702568719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9013923134067684255604484412309667899661702568719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9013923134067684255604484412309667899661702568719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH4)) = q11EdgeS002G026082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F00AtanDown ^ 2) 3 2 q11EdgeS002G026082F00AtanH4 q11EdgeS002G026082F00AtanH3 q11EdgeS002G026082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fec5d1b3237c5b3f : q11EdgeS002G026082F00AtanH2 = N3.frac (19075056399776731002023141655185877052094229001104791565861218923664824717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanH2_exact : hsum (-q11EdgeS002G026082F00AtanDown ^ 2) 2 4 = q11EdgeS002G026082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge8 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (-1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F00AtanH2 = N3.frac (19075056399776731002023141655185877052094229001104791565861218923664824717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fec5d1b3237c5b3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F00AtanH3 = N3.frac (9013923134067684255604484412309667899661702568719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b81c56fa0d7b2926
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1255490482559221079161 : Int) * (9013923134067684255604484412309667899661702568719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11316894705342363349200319009207500420049013950303993009859644941364759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH3) = N3.frac (-11316894705342363349200319009207500420049013950303993009859644941364759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11316894705342363349200319009207500420049013950303993009859644941364759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19075056399776731002023141655185877052094229001104791565861218923664824717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH3)) = N3.frac (19075056399776731002023141655185877052094229001104791565861218923664824717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19075056399776731002023141655185877052094229001104791565861218923664824717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19075056399776731002023141655185877052094229001104791565861218923664824717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH3)) = q11EdgeS002G026082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F00AtanDown ^ 2) 2 3 q11EdgeS002G026082F00AtanH3 q11EdgeS002G026082F00AtanH2 q11EdgeS002G026082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48093cd5a8158310 : q11EdgeS002G026082F00AtanH1 = N3.frac (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanH1_exact : hsum (-q11EdgeS002G026082F00AtanDown ^ 2) 1 5 = q11EdgeS002G026082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge8 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (-1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F00AtanH1 = N3.frac (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48093cd5a8158310
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F00AtanH2 = N3.frac (19075056399776731002023141655185877052094229001104791565861218923664824717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fec5d1b3237c5b3f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1255490482559221079161 : Int) * (19075056399776731002023141655185877052094229001104791565861218923664824717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-23948551764200046323054460042231780730435140595133833452590721092288353843242561753296646422437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH2) = N3.frac (-23948551764200046323054460042231780730435140595133833452590721092288353843242561753296646422437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-23948551764200046323054460042231780730435140595133833452590721092288353843242561753296646422437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH2)) = N3.frac (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH2)) = q11EdgeS002G026082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F00AtanDown ^ 2) 1 4 q11EdgeS002G026082F00AtanH2 q11EdgeS002G026082F00AtanH1 q11EdgeS002G026082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91c514195145444f : q11EdgeS002G026082F00AtanH0 = N3.frac (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanH0_exact : hsum (-q11EdgeS002G026082F00AtanDown ^ 2) 0 6 = q11EdgeS002G026082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge8 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (-1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F00AtanH0 = N3.frac (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91c514195145444f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F00AtanH1 = N3.frac (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48093cd5a8158310
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1255490482559221079161 : Int) * (9613024207957093489482609878339927173824735653631170655956913407949367049581131794795614331748443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12069060401701525312004166911148388827018128142640401001170777348270594837785608332667126044162332854849848158441496323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH1) = N3.frac (-12069060401701525312004166911148388827018128142640401001170777348270594837785608332667126044162332854849848158441496323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12069060401701525312004166911148388827018128142640401001170777348270594837785608332667126044162332854849848158441496323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH1)) = N3.frac (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F00AtanDown ^ 2)) * q11EdgeS002G026082F00AtanH1)) = q11EdgeS002G026082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F00AtanDown ^ 2) 0 5 q11EdgeS002G026082F00AtanH1 q11EdgeS002G026082F00AtanH0 q11EdgeS002G026082F00AtanH1_exact hBridge33
theorem q11EdgeS002G026082F00AtanP0_exact : (q11EdgeS002G026082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b3c7de3a0a81a64b : q11EdgeS002G026082F00AtanP1 = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanP1_exact : (q11EdgeS002G026082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G026082F00AtanP1 = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b3c7de3a0a81a64b
  have hBridge2 : q11EdgeS002G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge10 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1255490482559221079161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00AtanP0 * (q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1255490482559221079161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1255490482559221079161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F00AtanP0 * (q11EdgeS002G026082F00AtanDown ^ 2)) = q11EdgeS002G026082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00AtanDown ^ 2) 0 q11EdgeS002G026082F00AtanP0 q11EdgeS002G026082F00AtanP1 q11EdgeS002G026082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_54711144a79f6c87 : q11EdgeS002G026082F00AtanP2 = N3.frac (1576256351796785808753536306581993428463921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanP2_exact : (q11EdgeS002G026082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G026082F00AtanP2 = N3.frac (1576256351796785808753536306581993428463921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54711144a79f6c87
  have hBridge2 : q11EdgeS002G026082F00AtanP1 = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b3c7de3a0a81a64b
  have hBridge3 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge10 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1255490482559221079161 : Int) * (1255490482559221079161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1576256351796785808753536306581993428463921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00AtanP1 * (q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (1576256351796785808753536306581993428463921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1576256351796785808753536306581993428463921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1576256351796785808753536306581993428463921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F00AtanP1 * (q11EdgeS002G026082F00AtanDown ^ 2)) = q11EdgeS002G026082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00AtanDown ^ 2) 1 q11EdgeS002G026082F00AtanP1 q11EdgeS002G026082F00AtanP2 q11EdgeS002G026082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0cc5702a9922446 : q11EdgeS002G026082F00AtanP3 = N3.frac (1978974847754383959168916538097449435664777208296126156173450281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanP3_exact : (q11EdgeS002G026082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G026082F00AtanP3 = N3.frac (1978974847754383959168916538097449435664777208296126156173450281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d0cc5702a9922446
  have hBridge2 : q11EdgeS002G026082F00AtanP2 = N3.frac (1576256351796785808753536306581993428463921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54711144a79f6c87
  have hBridge3 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge10 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1576256351796785808753536306581993428463921 : Int) * (1255490482559221079161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1978974847754383959168916538097449435664777208296126156173450281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00AtanP2 * (q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (1978974847754383959168916538097449435664777208296126156173450281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1978974847754383959168916538097449435664777208296126156173450281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1978974847754383959168916538097449435664777208296126156173450281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F00AtanP2 * (q11EdgeS002G026082F00AtanDown ^ 2)) = q11EdgeS002G026082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00AtanDown ^ 2) 2 q11EdgeS002G026082F00AtanP2 q11EdgeS002G026082F00AtanP3 q11EdgeS002G026082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb64219b50a2cd02 : q11EdgeS002G026082F00AtanP4 = N3.frac (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanP4_exact : (q11EdgeS002G026082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G026082F00AtanP4 = N3.frac (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb64219b50a2cd02
  have hBridge2 : q11EdgeS002G026082F00AtanP3 = N3.frac (1978974847754383959168916538097449435664777208296126156173450281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d0cc5702a9922446
  have hBridge3 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge10 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1978974847754383959168916538097449435664777208296126156173450281 : Int) * (1255490482559221079161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00AtanP3 * (q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F00AtanP3 * (q11EdgeS002G026082F00AtanDown ^ 2)) = q11EdgeS002G026082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00AtanDown ^ 2) 3 q11EdgeS002G026082F00AtanP3 q11EdgeS002G026082F00AtanP4 q11EdgeS002G026082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe9a97c189190e7f : q11EdgeS002G026082F00AtanP5 = N3.frac (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanP5_exact : (q11EdgeS002G026082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G026082F00AtanP5 = N3.frac (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe9a97c189190e7f
  have hBridge2 : q11EdgeS002G026082F00AtanP4 = N3.frac (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb64219b50a2cd02
  have hBridge3 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge10 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2484584086579712584503733618948927422075394970860404978407008920006841130437598694241 : Int) * (1255490482559221079161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00AtanP4 * (q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F00AtanP4 * (q11EdgeS002G026082F00AtanDown ^ 2)) = q11EdgeS002G026082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00AtanDown ^ 2) 4 q11EdgeS002G026082F00AtanP4 q11EdgeS002G026082F00AtanP5 q11EdgeS002G026082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f7df3718128cea07 : q11EdgeS002G026082F00AtanP6 = N3.frac (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanP6_exact : (q11EdgeS002G026082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G026082F00AtanP6 = N3.frac (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7df3718128cea07
  have hBridge2 : q11EdgeS002G026082F00AtanP5 = N3.frac (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe9a97c189190e7f
  have hBridge3 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432901131 : Int) * (35432901131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1255490482559221079161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F00AtanDown ^ 2) = (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanDown) := pow_two q11EdgeS002G026082F00AtanDown
  have hBridge10 : (q11EdgeS002G026082F00AtanDown ^ 2) = N3.frac (1255490482559221079161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3119371673818924878303412581009183542546750223822373910965283041867952845082904476021198820124896495811801 : Int) * (1255490482559221079161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F00AtanP5 * (q11EdgeS002G026082F00AtanDown ^ 2)) = N3.frac (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F00AtanP5 * (q11EdgeS002G026082F00AtanDown ^ 2)) = q11EdgeS002G026082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F00AtanDown ^ 2) 5 q11EdgeS002G026082F00AtanP5 q11EdgeS002G026082F00AtanP6 q11EdgeS002G026082F00AtanP5_exact hBridge19
def q11EdgeS002G026082F00AtanSeries : QI := ⟨((1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Rat) / (45045 * 2 ^ 507)), ((1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G026082F00AtanShifted : QI := ⟨((1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Rat) / (45045 * 2 ^ 507)), ((1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G026082F00AtanPositive : QI := ⟨((542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G026082F00AtanValue : QI := ⟨((1656340907219 : Rat) / 1099511627776), ((1656340907221 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_34e581bb7faabd47 : q11EdgeS002G026082F00AtanSeries.lo = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4a2e088911db1db : q11EdgeS002G026082F00AtanSeries.hi = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanSeries_exact : atser q11EdgeS002G026082F00AtanRatio = q11EdgeS002G026082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082F00AtanRatio q11EdgeS002G026082F00AtanDown q11EdgeS002G026082F00AtanUp q11EdgeS002G026082F00AtanH0 q11EdgeS002G026082F00AtanP6 q11EdgeS002G026082F00AtanSeries
    q11EdgeS002G026082F00AtanDown_exact q11EdgeS002G026082F00AtanUp_exact q11EdgeS002G026082F00AtanH0_exact q11EdgeS002G026082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F00AtanDown = N3.frac (35432901131) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082F00AtanUp = N3.frac (70865802263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082F00AtanH0 = N3.frac (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91c514195145444f
  have hBridge7 : q11EdgeS002G026082F00AtanP6 = N3.frac (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7df3718128cea07
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35432901131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35432901131 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35432901131 : Int) * (8725719833710738184802995765696699408587464852475777052083042767977260665209435816854560558639116559650427974971998019837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (309177568164678346955150955678542791477505814483711708858857091999382850006581230706897867680711944967278478359019348330412197735647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanH0) = N3.frac (309177568164678346955150955678542791477505814483711708858857091999382850006581230706897867680711944967278478359019348330412197735647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35432901131 : Int) * (3916341448044487169920216864125708870599466901154874722321494520368080011705616405848934442489289653430053561969384671978978961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (138767339323797687181381041304645103167240583409927625754708594136360444783062428785856864222423605816408342885295588731138027635442104891 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanP6) = N3.frac (138767339323797687181381041304645103167240583409927625754708594136360444783062428785856864222423605816408342885295588731138027635442104891) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (138767339323797687181381041304645103167240583409927625754708594136360444783062428785856864222423605816408342885295588731138027635442104891 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (138767339323797687181381041304645103167240583409927625754708594136360444783062428785856864222423605816408342885295588731138027635442104891 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanP6) / (13 : Rat)) = N3.frac (138767339323797687181381041304645103167240583409927625754708594136360444783062428785856864222423605816408342885295588731138027635442104891) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((309177568164678346955150955678542791477505814483711708858857091999382850006581230706897867680711944967278478359019348330412197735647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (138767339323797687181381041304645103167240583409927625754708594136360444783062428785856864222423605816408342885295588731138027635442104891 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanH0) - ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanP6) / (13 : Rat))) = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((309177568164678346955150955678542791477505814483711708858857091999382850006581230706897867680711944967278478359019348330412197735647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (138767339323797687181381041304645103167240583409927625754708594136360444783062428785856864222423605816408342885295588731138027635442104891 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214761421249810846653713201294726645092746067226081889927797810670904687694138489166093722234382912349699892306376055986504904809469907421596294676568778899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanH0) + ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanP6) / (13 : Rat))) = N3.frac (1214761421249810846653713201294726645092746067226081889927797810670904687694138489166093722234382912349699892306376055986504904809469907421596294676568778899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((70865802263 : Int) * 549755813888 - (35432901131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G026082F00AtanUp - q11EdgeS002G026082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1214761421249810846653713201294726645092746067226081889927797810670904687694138489166093722234382912349699892306376055986504904809469907421596294676568778899 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanH0) + ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F00AtanUp - q11EdgeS002G026082F00AtanDown)) = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082F00AtanSeries.lo = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34e581bb7faabd47
  have hBridge52 : q11EdgeS002G026082F00AtanSeries.hi = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4a2e088911db1db
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanH0) - ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanP6) / (13 : Rat))) = q11EdgeS002G026082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanH0) + ((q11EdgeS002G026082F00AtanDown * q11EdgeS002G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F00AtanUp - q11EdgeS002G026082F00AtanDown)) = q11EdgeS002G026082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a450bdf3f3da7265 : q11EdgeS002G026082F00AtanShifted.lo = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1002df9994d68f8 : q11EdgeS002G026082F00AtanShifted.hi = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanShifted_exact : atanS q11EdgeS002G026082F00AtanReduced = q11EdgeS002G026082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082F00AtanReduced q11EdgeS002G026082F00AtanRatio q11EdgeS002G026082F00AtanIndex q11EdgeS002G026082F00AtanSeries q11EdgeS002G026082F00AtanShifted
    q11EdgeS002G026082F00AtanIndex_exact q11EdgeS002G026082F00AtanRatio_exact q11EdgeS002G026082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F00AtanSeries.lo = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34e581bb7faabd47
  have hBridge5 : q11EdgeS002G026082F00AtanSeries.hi = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4a2e088911db1db
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082F00AtanSeries.lo) = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082F00AtanSeries.hi) = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082F00AtanShifted.lo = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a450bdf3f3da7265
  have hBridge17 : q11EdgeS002G026082F00AtanShifted.hi = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1002df9994d68f8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082F00AtanSeries.lo) = q11EdgeS002G026082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082F00AtanSeries.hi) = q11EdgeS002G026082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_778bf0c576491eda : q11EdgeS002G026082F00AtanPositive.lo = N3.frac (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b85896d1ec58c3a : q11EdgeS002G026082F00AtanPositive.hi = N3.frac (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F00AtanPositive_exact : atanP q11EdgeS002G026082F00AtanMagnitude = q11EdgeS002G026082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082F00AtanMagnitude q11EdgeS002G026082F00AtanReduced q11EdgeS002G026082F00AtanShifted q11EdgeS002G026082F00AtanPositive
    q11EdgeS002G026082F00AtanReduced_exact q11EdgeS002G026082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F00AtanMagnitude = N3.frac (14543722054370442405429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (14543722054370442405429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13606349037820442405428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082F00AtanShifted.lo = N3.frac (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a450bdf3f3da7265
  have hBridge24 : q11EdgeS002G026082F00AtanShifted.hi = N3.frac (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1002df9994d68f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1214761421266976271879419240120725674293921992060364800491316319641906973490809005520480482776169922653959535353360236176002434268494010700950974951424960659 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F00AtanShifted.hi) = N3.frac (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1214761421249809884996051687376754478122129826035516940950554779872458207563581124188211375611751426361630830910787748276688709711040000635064781062781884269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F00AtanShifted.lo) = N3.frac (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082F00AtanPositive.lo = N3.frac (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_778bf0c576491eda
  have hBridge46 : q11EdgeS002G026082F00AtanPositive.hi = N3.frac (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b85896d1ec58c3a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F00AtanShifted.hi) = q11EdgeS002G026082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F00AtanShifted.lo) = q11EdgeS002G026082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082F00AtanValue_exact : atanI q11EdgeS002G026082F00AtanArgument = q11EdgeS002G026082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082F00AtanArgument q11EdgeS002G026082F00AtanMagnitude q11EdgeS002G026082F00AtanPositive q11EdgeS002G026082F00AtanValue
    q11EdgeS002G026082F00AtanMagnitude_exact q11EdgeS002G026082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F00AtanArgument = N3.frac (14543722054370442405429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (14543722054370442405429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14543722054370442405429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F00AtanPositive.lo = N3.frac (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_778bf0c576491eda
  have hBridge10 : q11EdgeS002G026082F00AtanPositive.hi = N3.frac (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b85896d1ec58c3a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1656340907219 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 348370703460039759400379853061356387018536803409410671385389423635267974752402637115988433763918831379261837802040446800184257359002616671859741130189905742201263275114496 rfl
  have hInt13 : (542293472121476360292167293616237341891779937930536292907811070604306087186157400318499281507104604477863060034253916257268733244323026111986958564399760586636747307913721 : Int) * 1099511627776 < ((1656340907219 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11614354969358947959835307811688544162123941131629009870164432995323692383946399321308688572068357973427836725610782200328905046049647805892171773285294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G026082F00AtanPositive.lo) = N3.frac (1656340907219) 1099511627776 := root129_rdn_cert (1656340907219 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1656340907221 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 348390872861960139605144725641676519036870130004813400443338980486365447255043700214780562746737387505079355449899777649236249732689808730126189412566847210190240871350271 rfl
  have hInt17 : (542293472121803783139490434254605709867282493952355433341698259896954690093915803934924584568670186335547148193437752501184008943878053384039660826022248555258111852899847 : Int) * 1099511627776 ≤ (1656340907221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11594185567438567755070435231368412143790614536226280812214876144226219881305336222516559589249801847610319077751451351276912672362455747625723490908352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G026082F00AtanPositive.hi) = N3.frac (1656340907221) 1099511627776 := root129_rup_cert (1656340907221 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082F00AtanValue.lo = N3.frac (1656340907219) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G026082F00AtanValue.hi = N3.frac (1656340907221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656340907219 : Int) * 1099511627776 = (1656340907219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082F00AtanPositive.lo) = q11EdgeS002G026082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656340907221 : Int) * 1099511627776 = (1656340907221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082F00AtanPositive.hi) = q11EdgeS002G026082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082F00 : EV := ⟨⟨((7952551031 : Rat) / 17179869184), ((508963265989 : Rat) / 1099511627776)⟩, ⟨((2337813420213 : Rat) / 2199023255552), ((2337813420215 : Rat) / 2199023255552)⟩, ⟨((1656340907219 : Rat) / 1099511627776), ((1656340907221 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G026082F00AtU_exact : edge q11EdgeS002G026082F00U q11EdgeS002G026082Y = q11EdgeS002G026082F00 := by
  refine q11Edge082_exact q11EdgeS002G026082F00U q11EdgeS002G026082Y q11EdgeS002G026082F00LogArgument q11EdgeS002G026082F00AtanArgument q11EdgeS002G026082F00LogValue q11EdgeS002G026082F00AtanValue q11EdgeS002G026082F00
    q11EdgeS002G026082F00LogArgument_exact q11EdgeS002G026082F00AtanArgument_exact q11EdgeS002G026082F00LogValue_exact q11EdgeS002G026082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F00U = N3.frac (14543722054370442405429) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (14543722054370442405429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14543722054370442405429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082F00LogValue.lo = N3.frac (2337813420213) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082F00LogValue.hi = N3.frac (2337813420215) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2337813420213 : Int) * (2199023255552 : Int) = (2337813420213 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.lo) = N3.frac (2337813420213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2337813420215 : Int) * (2199023255552 : Int) = (2337813420215 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.hi) = N3.frac (2337813420215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082F00AtanValue.lo = N3.frac (1656340907219) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G026082F00AtanValue.hi = N3.frac (1656340907221) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2337813420213 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138790164661 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.lo) - (1 : Rat)) = N3.frac (138790164661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (651106303454729729288836218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14543722054370442405429 : Int) * (138790164661 : Int) * (651106303454729729288836218880000 : Int) = (118736798747640640949465166490857 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.lo) - (1 : Rat))) = N3.frac (118736798747640640949465166490857) (651106303454729729288836218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (1656340907219 : Int) * (8647505592758129217117356032 : Int) = (2425951988492246408553828125 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.lo) = N3.frac (2425951988492246408553828125) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (651106303454729729288836218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((118736798747640640949465166490857 : Int) * 8647505592758129217117356032 + (2425951988492246408553828125 : Int) * 651106303454729729288836218880000) * (11068807158730405397910215720960000 : Int) = (5123744123979966299089807830344569 : Int) * 651106303454729729288836218880000 * 8647505592758129217117356032 := rfl
  have hBridge57 : ((q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.lo)) = N3.frac (5123744123979966299089807830344569) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2337813420215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138790164663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.hi) - (1 : Rat)) = N3.frac (138790164663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (381683005473462255100352266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14543722054370442405429 : Int) * (138790164663 : Int) * (381683005473462255100352266240000 : Int) = (69604330301344080698263748798463 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.hi) - (1 : Rat))) = N3.frac (69604330301344080698263748798463) (381683005473462255100352266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (1656340907221 : Int) * (8647505592758129217117356032 : Int) = (2425951988495175699230546875 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.hi) = N3.frac (2425951988495175699230546875) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (381683005473462255100352266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((69604330301344080698263748798463 : Int) * 8647505592758129217117356032 + (2425951988495175699230546875 : Int) * 381683005473462255100352266240000) * (11068807158730405397910215720960000 : Int) = (5123744124012803235264748715155427 : Int) * 381683005473462255100352266240000 * 8647505592758129217117356032 := rfl
  have hBridge77 : ((q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.hi)) = N3.frac (5123744124012803235264748715155427) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (508963265984 : Int) * 11068807158730405397910215720960000 ≤ (5123744123979966299089807830344569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10421270841130593015405104326508544 rfl
  have hInt80 : (5123744123979966299089807830344569 : Int) * 1099511627776 < ((508963265984 : Int)+1) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647536317599812382505111394451455 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.lo))) = N3.frac (508963265984) 1099511627776 := root129_rdn_cert (508963265984 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((508963265989 : Int)-1) * 11068807158730405397910215720960000 < (5123744124012803235264748715155427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250635351094842782724434901860351 rfl
  have hInt84 : (5123744124012803235264748715155427 : Int) * 1099511627776 ≤ (508963265989 : Int) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8818171807635562615185780819099648 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.hi))) = N3.frac (508963265989) 1099511627776 := root129_rup_cert (508963265989 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082F00.g.lo = N3.frac (7952551031) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (508963265984 : Int) * 17179869184 = (7952551031 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.lo))) = q11EdgeS002G026082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082F00.g.hi = N3.frac (508963265989) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (508963265989 : Int) * 1099511627776 = (508963265989 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F00AtanValue.hi))) = q11EdgeS002G026082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082F00.l.lo = N3.frac (2337813420213) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2337813420213 : Int) * 2199023255552 = (2337813420213 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.lo) = q11EdgeS002G026082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082F00.l.hi = N3.frac (2337813420215) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2337813420215 : Int) * 2199023255552 = (2337813420215 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F00LogValue.hi) = q11EdgeS002G026082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082F00.a.lo = N3.frac (1656340907219) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1656340907219 : Int) * 1099511627776 = (1656340907219 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G026082F00AtanValue.lo = q11EdgeS002G026082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082F00.a.hi = N3.frac (1656340907221) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1656340907221 : Int) * 1099511627776 = (1656340907221 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G026082F00AtanValue.hi = q11EdgeS002G026082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082F00_exact : edge (q11EdgeS002G026082X + frequencyEdge 0) q11EdgeS002G026082Y = q11EdgeS002G026082F00 := by
  rw [q11EdgeS002G026082F00U_exact]
  exact q11EdgeS002G026082F00AtU_exact

end Li2Lean.P0.Q11Data
end
