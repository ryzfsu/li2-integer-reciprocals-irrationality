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
def q11EdgeS002G026082P08U : Rat := ((5735078271785324596679 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082P08LogArgument : Rat := ((33769790955660192075710378046167034017829041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082P08AtanArgument : Rat := ((5735078271785324596679 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082P08U_exact : q11EdgeS002G026082X - pinnedEdge 8 = q11EdgeS002G026082P08U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (40 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (5735078271785324596679 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 8) = N3.frac (5735078271785324596679) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P08U = N3.frac (5735078271785324596679) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5735078271785324596679 : Int) * 5033510732905781605000 = (5735078271785324596679 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 8) = q11EdgeS002G026082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P08LogArgument_exact : q11EdgeS002G026082P08U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P08LogArgument := by
  have hBridge1 : q11EdgeS002G026082P08U = N3.frac (5735078271785324596679) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5735078271785324596679 : Int) * (5735078271785324596679 : Int) * (25336230298277698684051810035956376025000000 : Int) = (32891122783504145501807878046167034017829041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082P08U * q11EdgeS002G026082P08U) = N3.frac (32891122783504145501807878046167034017829041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08U ^ 2) = (q11EdgeS002G026082P08U * q11EdgeS002G026082P08U) := pow_two q11EdgeS002G026082P08U
  have hBridge8 : (q11EdgeS002G026082P08U ^ 2) = N3.frac (32891122783504145501807878046167034017829041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32891122783504145501807878046167034017829041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (33769790955660192075710378046167034017829041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P08U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P08LogArgument = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33769790955660192075710378046167034017829041 : Int) * 25336230298277698684051810035956376025000000 = (33769790955660192075710378046167034017829041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082P08U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P08AtanArgument_exact : q11EdgeS002G026082P08U / q11EdgeS002G026082Y = q11EdgeS002G026082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P08U = N3.frac (5735078271785324596679) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5735078271785324596679 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (5735078271785324596679 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P08U / q11EdgeS002G026082Y) = N3.frac (5735078271785324596679) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P08AtanArgument = N3.frac (5735078271785324596679) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5735078271785324596679 : Int) * 937373016550000000000 = (5735078271785324596679 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P08U / q11EdgeS002G026082Y) = q11EdgeS002G026082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P08LogK : Int := 0
def q11EdgeS002G026082P08LogDown : Rat := ((732750637845 : Rat) / 549755813888)
def q11EdgeS002G026082P08LogUp : Rat := ((1465501275691 : Rat) / 1099511627776)
def q11EdgeS002G026082P08LogY : Rat := ((182994823957 : Rat) / 1282506451733)
theorem q11EdgeS002G026082P08LogK_exact : logRed q11EdgeS002G026082P08LogArgument = q11EdgeS002G026082P08LogK := by
  have hBridge1 : q11EdgeS002G026082P08LogArgument = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4484683926763235512875423805701348205388561 : Int) * 33769790955660192075710378046167034017829041 + (-5977481137724690222337802955282002050451803 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P08LogArgument.num = (33769790955660192075710378046167034017829041 : Int) ∧ q11EdgeS002G026082P08LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (4484683926763235512875423805701348205388561) (-5977481137724690222337802955282002050451803) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33769790955660192075710378046167034017829041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33769790955660192075710378046167034017829041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33769790955660192075710378046167034017829041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33769790955660192075710378046167034017829041 : Int) * 1 * (25336230298277698684051810035956376025000000 : Int) = (33769790955660192075710378046167034017829041 : Int) * 25336230298277698684051810035956376025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P08LogArgument / pow2z (0 : Int)) = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33769790955660192075710378046167034017829041 : Int) * 3 ≤ (4 : Int) * 25336230298277698684051810035956376025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35548326130218509076106005324402046512877 rfl
  have hBridge42 : (q11EdgeS002G026082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt45 : (2 : Int) * 25336230298277698684051810035956376025000000 ≤ (33769790955660192075710378046167034017829041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50636912270425178859027514066588350003487123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33769790955660192075710378046167034017829041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G026082P08LogDown_exact : rdn (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK) = q11EdgeS002G026082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogArgument = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33769790955660192075710378046167034017829041 : Int) * 1 * (25336230298277698684051810035956376025000000 : Int) = (33769790955660192075710378046167034017829041 : Int) * 25336230298277698684051810035956376025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK) = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25336230298277698684051810035956376025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465501275690 : Int) * 25336230298277698684051810035956376025000000 ≤ (33769790955660192075710378046167034017829041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11583798533772131329836216706342943345042816 rfl
  have hInt18 : (33769790955660192075710378046167034017829041 : Int) * 1099511627776 < ((1465501275690 : Int)+1) * 25336230298277698684051810035956376025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13752431764505567354215593329613432679957183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK)) = N3.frac (1465501275690) 1099511627776 := root129_rdn_cert (1465501275690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P08LogDown = N3.frac (732750637845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465501275690 : Int) * 549755813888 = (732750637845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK)) = q11EdgeS002G026082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P08LogUp_exact : rup (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK) = q11EdgeS002G026082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogArgument = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33769790955660192075710378046167034017829041 : Int) * 1 * (25336230298277698684051810035956376025000000 : Int) = (33769790955660192075710378046167034017829041 : Int) * 25336230298277698684051810035956376025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK) = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25336230298277698684051810035956376025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465501275691 : Int)-1) * 25336230298277698684051810035956376025000000 < (33769790955660192075710378046167034017829041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11583798533772131329836216706342943345042815 rfl
  have hInt18 : (33769790955660192075710378046167034017829041 : Int) * 1099511627776 ≤ (1465501275691 : Int) * 25336230298277698684051810035956376025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13752431764505567354215593329613432679957184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK)) = N3.frac (1465501275691) 1099511627776 := root129_rup_cert (1465501275691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P08LogUp = N3.frac (1465501275691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465501275691 : Int) * 1099511627776 = (1465501275691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P08LogArgument / pow2z q11EdgeS002G026082P08LogK)) = q11EdgeS002G026082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P08LogY_exact : logCoordinate q11EdgeS002G026082P08LogDown = q11EdgeS002G026082P08LogY := by
  have hBridge1 : q11EdgeS002G026082P08LogDown = N3.frac (732750637845) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732750637845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182994823957 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P08LogDown - (1 : Rat)) = N3.frac (182994823957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732750637845 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1282506451733 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P08LogDown + (1 : Rat)) = N3.frac (1282506451733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182994823957 : Int) * 549755813888 * (1282506451733 : Int) = (182994823957 : Int) * 549755813888 * (1282506451733 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P08LogDown - (1 : Rat)) / (q11EdgeS002G026082P08LogDown + (1 : Rat))) = N3.frac (182994823957) (1282506451733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P08LogDown = ((q11EdgeS002G026082P08LogDown - (1 : Rat)) / (q11EdgeS002G026082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P08LogDown = N3.frac (182994823957) (1282506451733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt23 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182994823957 : Int) * 1282506451733 = (182994823957 : Int) * 1282506451733 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P08LogDown = q11EdgeS002G026082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P08LogH0 : Rat := ((3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332 : Rat) / 3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435)
def q11EdgeS002G026082P08LogH1 : Rat := ((778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153 : Rat) / 2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915)
def q11EdgeS002G026082P08LogH2 : Rat := ((284490799305332820565565278020135154428809883374187282474936280991604760352 : Rat) / 1401741415245105443868676575610999151344070790001867900207636556954481869235)
def q11EdgeS002G026082P08LogH3 : Rat := ((24740963321259078436453042918941719023977556632349 : Rat) / 170442848472388413105973745518311231582693983303823)
def q11EdgeS002G026082P08LogH4 : Rat := ((1672221339678177203270620 : Rat) / 14803405188630928728329601)
def q11EdgeS002G026082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P08LogP1 : Rat := ((33487105595053421137849 : Rat) / 1644822798736769858703289)
def q11EdgeS002G026082P08LogP2 : Rat := ((1121386241134258142593311882148279081860346801 : Rat) / 2705442039244260525491646754258908437820539417521)
def q11EdgeS002G026082P08LogP3 : Rat := ((37551979469702940721980407296619445074188775227497636336823167171049 : Rat) / 4449972746809858551964052620987298893155780285720215556214719228426926569)
def q11EdgeS002G026082P08LogP4 : Rat := ((1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601 : Rat) / 7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441)
def q11EdgeS002G026082P08LogP5 : Rat := ((42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249 : Rat) / 12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449)
def q11EdgeS002G026082P08LogP6 : Rat := ((1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401 : Rat) / 19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761)
theorem q11EdgeS002G026082P08LogH6_exact : hsum (q11EdgeS002G026082P08LogY ^ 2) 6 0 = q11EdgeS002G026082P08LogH6 := by
  have hBridge1 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt2 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge6 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge8 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P08LogH5_exact : hsum (q11EdgeS002G026082P08LogY ^ 2) 5 1 = q11EdgeS002G026082P08LogH5 := by
  have hBridge1 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt2 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge6 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge8 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33487105595053421137849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1644822798736769858703289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH6)) = q11EdgeS002G026082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 5 0 q11EdgeS002G026082P08LogH6 q11EdgeS002G026082P08LogH5 q11EdgeS002G026082P08LogH6_exact hBridge32
theorem q11EdgeS002G026082P08LogH4_exact : hsum (q11EdgeS002G026082P08LogY ^ 2) 4 2 = q11EdgeS002G026082P08LogH4 := by
  have hBridge1 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt2 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge6 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge8 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogH4 = N3.frac (1672221339678177203270620) (14803405188630928728329601) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33487105595053421137849 : Int) * (1 : Int) * (1644822798736769858703289 : Int) = (3044282326823038285259 : Int) * 1644822798736769858703289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH5) = N3.frac (3044282326823038285259) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14803405188630928728329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1644822798736769858703289 + (3044282326823038285259 : Int) * 9) * (14803405188630928728329601 : Int) = (1672221339678177203270620 : Int) * 9 * 1644822798736769858703289 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH5)) = N3.frac (1672221339678177203270620) (14803405188630928728329601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14803405188630928728329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14803405188630928728329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1672221339678177203270620 : Int) * 14803405188630928728329601 = (1672221339678177203270620 : Int) * 14803405188630928728329601 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH5)) = q11EdgeS002G026082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 4 1 q11EdgeS002G026082P08LogH5 q11EdgeS002G026082P08LogH4 q11EdgeS002G026082P08LogH5_exact hBridge32
theorem q11EdgeS002G026082P08LogH3_exact : hsum (q11EdgeS002G026082P08LogY ^ 2) 3 3 = q11EdgeS002G026082P08LogH3 := by
  have hBridge1 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt2 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge6 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge8 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogH3 = N3.frac (24740963321259078436453042918941719023977556632349) (170442848472388413105973745518311231582693983303823) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P08LogH4 = N3.frac (1672221339678177203270620) (14803405188630928728329601) := rfl
  have hInt19 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14803405188630928728329601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24348978353198344729424820788330175940384854757689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33487105595053421137849 : Int) * (1672221339678177203270620 : Int) * (24348978353198344729424820788330175940384854757689 : Int) = (55997852580104815289746018658791869084671696380 : Int) * 1644822798736769858703289 * 14803405188630928728329601 := rfl
  have hBridge23 : ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH4) = N3.frac (55997852580104815289746018658791869084671696380) (24348978353198344729424820788330175940384854757689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24348978353198344729424820788330175940384854757689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170442848472388413105973745518311231582693983303823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24348978353198344729424820788330175940384854757689 + (55997852580104815289746018658791869084671696380 : Int) * 7) * (170442848472388413105973745518311231582693983303823 : Int) = (24740963321259078436453042918941719023977556632349 : Int) * 7 * 24348978353198344729424820788330175940384854757689 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH4)) = N3.frac (24740963321259078436453042918941719023977556632349) (170442848472388413105973745518311231582693983303823) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170442848472388413105973745518311231582693983303823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170442848472388413105973745518311231582693983303823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24740963321259078436453042918941719023977556632349 : Int) * 170442848472388413105973745518311231582693983303823 = (24740963321259078436453042918941719023977556632349 : Int) * 170442848472388413105973745518311231582693983303823 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH4)) = q11EdgeS002G026082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 3 2 q11EdgeS002G026082P08LogH4 q11EdgeS002G026082P08LogH3 q11EdgeS002G026082P08LogH4_exact hBridge32
theorem q11EdgeS002G026082P08LogH2_exact : hsum (q11EdgeS002G026082P08LogY ^ 2) 2 4 = q11EdgeS002G026082P08LogH2 := by
  have hBridge1 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt2 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge6 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge8 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogH2 = N3.frac (284490799305332820565565278020135154428809883374187282474936280991604760352) (1401741415245105443868676575610999151344070790001867900207636556954481869235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P08LogH3 = N3.frac (24740963321259078436453042918941719023977556632349) (170442848472388413105973745518311231582693983303823) := rfl
  have hInt19 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170442848472388413105973745518311231582693983303823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280348283049021088773735315122199830268814158000373580041527311390896373847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33487105595053421137849 : Int) * (24740963321259078436453042918941719023977556632349 : Int) * (280348283049021088773735315122199830268814158000373580041527311390896373847 : Int) = (828503251262346358365992579587064831999145074762740486681793920141677301 : Int) * 1644822798736769858703289 * 170442848472388413105973745518311231582693983303823 := rfl
  have hBridge23 : ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH3) = N3.frac (828503251262346358365992579587064831999145074762740486681793920141677301) (280348283049021088773735315122199830268814158000373580041527311390896373847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280348283049021088773735315122199830268814158000373580041527311390896373847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1401741415245105443868676575610999151344070790001867900207636556954481869235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 280348283049021088773735315122199830268814158000373580041527311390896373847 + (828503251262346358365992579587064831999145074762740486681793920141677301 : Int) * 5) * (1401741415245105443868676575610999151344070790001867900207636556954481869235 : Int) = (284490799305332820565565278020135154428809883374187282474936280991604760352 : Int) * 5 * 280348283049021088773735315122199830268814158000373580041527311390896373847 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH3)) = N3.frac (284490799305332820565565278020135154428809883374187282474936280991604760352) (1401741415245105443868676575610999151344070790001867900207636556954481869235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1401741415245105443868676575610999151344070790001867900207636556954481869235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1401741415245105443868676575610999151344070790001867900207636556954481869235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284490799305332820565565278020135154428809883374187282474936280991604760352 : Int) * 1401741415245105443868676575610999151344070790001867900207636556954481869235 = (284490799305332820565565278020135154428809883374187282474936280991604760352 : Int) * 1401741415245105443868676575610999151344070790001867900207636556954481869235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH3)) = q11EdgeS002G026082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 2 3 q11EdgeS002G026082P08LogH3 q11EdgeS002G026082P08LogH2 q11EdgeS002G026082P08LogH3_exact hBridge32
theorem q11EdgeS002G026082P08LogH1_exact : hsum (q11EdgeS002G026082P08LogY ^ 2) 1 5 = q11EdgeS002G026082P08LogH1 := by
  have hBridge1 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt2 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge6 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge8 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogH1 = N3.frac (778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153) (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P08LogH2 = N3.frac (284490799305332820565565278020135154428809883374187282474936280991604760352) (1401741415245105443868676575610999151344070790001867900207636556954481869235) := rfl
  have hInt19 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1401741415245105443868676575610999151344070790001867900207636556954481869235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33487105595053421137849 : Int) * (284490799305332820565565278020135154428809883374187282474936280991604760352 : Int) * (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) = (9526773437158830631104734463974055497388910124613396781181030254527896191366437285754488801762848 : Int) * 1644822798736769858703289 * 1401741415245105443868676575610999151344070790001867900207636556954481869235 := rfl
  have hBridge23 : ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH2) = N3.frac (9526773437158830631104734463974055497388910124613396781181030254527896191366437285754488801762848) (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 + (9526773437158830631104734463974055497388910124613396781181030254527896191366437285754488801762848 : Int) * 3) * (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) = (778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153 : Int) * 3 * 2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH2)) = N3.frac (778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153) (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153 : Int) * 2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 = (778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153 : Int) * 2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH2)) = q11EdgeS002G026082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 1 4 q11EdgeS002G026082P08LogH2 q11EdgeS002G026082P08LogH1 q11EdgeS002G026082P08LogH2_exact hBridge32
theorem q11EdgeS002G026082P08LogH0_exact : hsum (q11EdgeS002G026082P08LogY ^ 2) 0 6 = q11EdgeS002G026082P08LogH0 := by
  have hBridge1 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt2 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge6 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge8 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P08LogH0 = N3.frac (3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332) (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P08LogH1 = N3.frac (778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153) (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915) := rfl
  have hInt19 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33487105595053421137849 : Int) * (778065519346723836110369148101977041318448832017852834143565622580301048540524385717023194789234153 : Int) * (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) = (26055162206233821662495980847396485125135606471619960805897682154240236332346000510564468106443472993486152091188551756897 : Int) * 1644822798736769858703289 * 2305616237728695016437793240914008957463179765679718312087153776977319457047473845293806117962413915 := rfl
  have hBridge23 : ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH1) = N3.frac (26055162206233821662495980847396485125135606471619960805897682154240236332346000510564468106443472993486152091188551756897) (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 + (26055162206233821662495980847396485125135606471619960805897682154240236332346000510564468106443472993486152091188551756897 : Int) * 1) * (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) = (3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332 : Int) * 1 * 3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH1)) = N3.frac (3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332) (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332 : Int) * 3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 = (3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332 : Int) * 3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P08LogY ^ 2) * q11EdgeS002G026082P08LogH1)) = q11EdgeS002G026082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 0 5 q11EdgeS002G026082P08LogH1 q11EdgeS002G026082P08LogH0 q11EdgeS002G026082P08LogH1_exact hBridge32
theorem q11EdgeS002G026082P08LogP0_exact : (q11EdgeS002G026082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P08LogP0 := by
  have hBridge1 : q11EdgeS002G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P08LogP1_exact : (q11EdgeS002G026082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P08LogP1 := by
  have hBridge1 : q11EdgeS002G026082P08LogP1 = N3.frac (33487105595053421137849) (1644822798736769858703289) := rfl
  have hBridge2 : q11EdgeS002G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt4 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge8 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge10 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33487105595053421137849 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1 * 1644822798736769858703289 := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogP0 * (q11EdgeS002G026082P08LogY ^ 2)) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33487105595053421137849 : Int) * 1644822798736769858703289 = (33487105595053421137849 : Int) * 1644822798736769858703289 := rfl
  have hBridge19 : (q11EdgeS002G026082P08LogP0 * (q11EdgeS002G026082P08LogY ^ 2)) = q11EdgeS002G026082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 0 q11EdgeS002G026082P08LogP0 q11EdgeS002G026082P08LogP1 q11EdgeS002G026082P08LogP0_exact hBridge19
theorem q11EdgeS002G026082P08LogP2_exact : (q11EdgeS002G026082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P08LogP2 := by
  have hBridge1 : q11EdgeS002G026082P08LogP2 = N3.frac (1121386241134258142593311882148279081860346801) (2705442039244260525491646754258908437820539417521) := rfl
  have hBridge2 : q11EdgeS002G026082P08LogP1 = N3.frac (33487105595053421137849) (1644822798736769858703289) := rfl
  have hBridge3 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt4 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge8 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge10 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge9.trans hBridge8
  have hInt11 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2705442039244260525491646754258908437820539417521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33487105595053421137849 : Int) * (33487105595053421137849 : Int) * (2705442039244260525491646754258908437820539417521 : Int) = (1121386241134258142593311882148279081860346801 : Int) * 1644822798736769858703289 * 1644822798736769858703289 := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogP1 * (q11EdgeS002G026082P08LogY ^ 2)) = N3.frac (1121386241134258142593311882148279081860346801) (2705442039244260525491646754258908437820539417521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2705442039244260525491646754258908437820539417521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2705442039244260525491646754258908437820539417521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1121386241134258142593311882148279081860346801 : Int) * 2705442039244260525491646754258908437820539417521 = (1121386241134258142593311882148279081860346801 : Int) * 2705442039244260525491646754258908437820539417521 := rfl
  have hBridge19 : (q11EdgeS002G026082P08LogP1 * (q11EdgeS002G026082P08LogY ^ 2)) = q11EdgeS002G026082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 1 q11EdgeS002G026082P08LogP1 q11EdgeS002G026082P08LogP2 q11EdgeS002G026082P08LogP1_exact hBridge19
theorem q11EdgeS002G026082P08LogP3_exact : (q11EdgeS002G026082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P08LogP3 := by
  have hBridge1 : q11EdgeS002G026082P08LogP3 = N3.frac (37551979469702940721980407296619445074188775227497636336823167171049) (4449972746809858551964052620987298893155780285720215556214719228426926569) := rfl
  have hBridge2 : q11EdgeS002G026082P08LogP2 = N3.frac (1121386241134258142593311882148279081860346801) (2705442039244260525491646754258908437820539417521) := rfl
  have hBridge3 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt4 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge8 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge10 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge9.trans hBridge8
  have hInt11 : (2705442039244260525491646754258908437820539417521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4449972746809858551964052620987298893155780285720215556214719228426926569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1121386241134258142593311882148279081860346801 : Int) * (33487105595053421137849 : Int) * (4449972746809858551964052620987298893155780285720215556214719228426926569 : Int) = (37551979469702940721980407296619445074188775227497636336823167171049 : Int) * 2705442039244260525491646754258908437820539417521 * 1644822798736769858703289 := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogP2 * (q11EdgeS002G026082P08LogY ^ 2)) = N3.frac (37551979469702940721980407296619445074188775227497636336823167171049) (4449972746809858551964052620987298893155780285720215556214719228426926569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4449972746809858551964052620987298893155780285720215556214719228426926569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4449972746809858551964052620987298893155780285720215556214719228426926569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37551979469702940721980407296619445074188775227497636336823167171049 : Int) * 4449972746809858551964052620987298893155780285720215556214719228426926569 = (37551979469702940721980407296619445074188775227497636336823167171049 : Int) * 4449972746809858551964052620987298893155780285720215556214719228426926569 := rfl
  have hBridge19 : (q11EdgeS002G026082P08LogP2 * (q11EdgeS002G026082P08LogY ^ 2)) = q11EdgeS002G026082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 2 q11EdgeS002G026082P08LogP2 q11EdgeS002G026082P08LogP3 q11EdgeS002G026082P08LogP2_exact hBridge19
theorem q11EdgeS002G026082P08LogP4_exact : (q11EdgeS002G026082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P08LogP4 := by
  have hBridge1 : q11EdgeS002G026082P08LogP4 = N3.frac (1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601) (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441) := rfl
  have hBridge2 : q11EdgeS002G026082P08LogP3 = N3.frac (37551979469702940721980407296619445074188775227497636336823167171049) (4449972746809858551964052620987298893155780285720215556214719228426926569) := rfl
  have hBridge3 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt4 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge8 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge10 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge9.trans hBridge8
  have hInt11 : (4449972746809858551964052620987298893155780285720215556214719228426926569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37551979469702940721980407296619445074188775227497636336823167171049 : Int) * (33487105595053421137849 : Int) * (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 : Int) = (1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601 : Int) * 4449972746809858551964052620987298893155780285720215556214719228426926569 * 1644822798736769858703289 := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogP3 * (q11EdgeS002G026082P08LogY ^ 2)) = N3.frac (1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601) (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601 : Int) * 7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 = (1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601 : Int) * 7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 := rfl
  have hBridge19 : (q11EdgeS002G026082P08LogP3 * (q11EdgeS002G026082P08LogY ^ 2)) = q11EdgeS002G026082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 3 q11EdgeS002G026082P08LogP3 q11EdgeS002G026082P08LogP4 q11EdgeS002G026082P08LogP3_exact hBridge19
theorem q11EdgeS002G026082P08LogP5_exact : (q11EdgeS002G026082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P08LogP5 := by
  have hBridge1 : q11EdgeS002G026082P08LogP5 = N3.frac (42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249) (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449) := rfl
  have hBridge2 : q11EdgeS002G026082P08LogP4 = N3.frac (1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601) (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441) := rfl
  have hBridge3 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt4 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge8 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge10 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge9.trans hBridge8
  have hInt11 : (7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1257507101805220548710737255378393434652131997813935618217383013465326391727336379990933601 : Int) * (33487105595053421137849 : Int) * (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 : Int) = (42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249 : Int) * 7319416627710142909326327748933361769724380208507042260594138974531172879515789985059701961785441 * 1644822798736769858703289 := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogP4 * (q11EdgeS002G026082P08LogY ^ 2)) = N3.frac (42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249) (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249 : Int) * 12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 = (42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249 : Int) * 12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 := rfl
  have hBridge19 : (q11EdgeS002G026082P08LogP4 * (q11EdgeS002G026082P08LogY ^ 2)) = q11EdgeS002G026082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 4 q11EdgeS002G026082P08LogP4 q11EdgeS002G026082P08LogP5 q11EdgeS002G026082P08LogP4_exact hBridge19
theorem q11EdgeS002G026082P08LogP6_exact : (q11EdgeS002G026082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P08LogP6 := by
  have hBridge1 : q11EdgeS002G026082P08LogP6 = N3.frac (1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401) (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761) := rfl
  have hBridge2 : q11EdgeS002G026082P08LogP5 = N3.frac (42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249) (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449) := rfl
  have hBridge3 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hInt4 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge8 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge10 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge9.trans hBridge8
  have hInt11 : (12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42110273104681013097171932744837266341796665375002279326594072657786693604524010029195682449297685904269226964249 : Int) * (33487105595053421137849 : Int) * (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 : Int) = (1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401 : Int) * 12039143342710647147686496760215317689424583062134432024802130361287866526215467832679630917142057299993551525039499015449 * 1644822798736769858703289 := rfl
  have hBridge15 : (q11EdgeS002G026082P08LogP5 * (q11EdgeS002G026082P08LogY ^ 2)) = N3.frac (1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401) (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401 : Int) * 19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 = (1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401 : Int) * 19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 := rfl
  have hBridge19 : (q11EdgeS002G026082P08LogP5 * (q11EdgeS002G026082P08LogY ^ 2)) = q11EdgeS002G026082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08LogY ^ 2) 5 q11EdgeS002G026082P08LogP5 q11EdgeS002G026082P08LogP6 q11EdgeS002G026082P08LogP5_exact hBridge19
def q11EdgeS002G026082P08LogPositive : QI := ⟨((157962022537 : Rat) / 549755813888), ((315924045121 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P08LogPositive_exact : logPos q11EdgeS002G026082P08LogArgument q11EdgeS002G026082P08LogK = q11EdgeS002G026082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P08LogArgument q11EdgeS002G026082P08LogK q11EdgeS002G026082P08LogDown q11EdgeS002G026082P08LogUp q11EdgeS002G026082P08LogY q11EdgeS002G026082P08LogH0 q11EdgeS002G026082P08LogP6 q11EdgeS002G026082P08LogPositive
    q11EdgeS002G026082P08LogDown_exact q11EdgeS002G026082P08LogUp_exact q11EdgeS002G026082P08LogY_exact q11EdgeS002G026082P08LogH0_exact q11EdgeS002G026082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P08LogDown = N3.frac (732750637845) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082P08LogUp = N3.frac (1465501275691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P08LogY = N3.frac (182994823957) (1282506451733) := rfl
  have hBridge7 : q11EdgeS002G026082P08LogH0 = N3.frac (3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332) (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435) := rfl
  have hBridge8 : q11EdgeS002G026082P08LogP6 = N3.frac (1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401) (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732750637845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732750637844 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1282506451733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282506451732 rfl
  have hInt15 : (0 : Int) * 1282506451733 ≤ (182994823957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182994823957 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G026082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182994823957 : Int) * (3818385315160087673183742460315221557293879271043966048618568745959918192090218367804648207006191522491454882478630741623332 : Int) * (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 : Int) = (698744748547714207026944701239810027604444826518302054674039890708237484539671220078099475207413711667349592255985156377769991743764724 : Int) * 1282506451733 * 3792330152953853851521246479467825072168743664572346087812671063805677955757872367294083738899748049497968730387442189866435 := rfl
  have hBridge21 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0) = N3.frac (698744748547714207026944701239810027604444826518302054674039890708237484539671220078099475207413711667349592255985156377769991743764724) (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (698744748547714207026944701239810027604444826518302054674039890708237484539671220078099475207413711667349592255985156377769991743764724 : Int) * (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 : Int) = (1397489497095428414053889402479620055208889653036604109348079781416474969079342440156198950414827423334699184511970312755539983487529448 : Int) * 1 * 4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) = N3.frac (1397489497095428414053889402479620055208889653036604109348079781416474969079342440156198950414827423334699184511970312755539983487529448) (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25396522935104834941820038657454539457762628696207225439301644547600488163520050713448748035305547336326224992877822247399757570883150443018399450201646131813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182994823957 : Int) * (1410151162092991153080958709304440725330100003979899048786667724835000492567724638322800054927519762532126226292756223464420813623760401 : Int) * (25396522935104834941820038657454539457762628696207225439301644547600488163520050713448748035305547336326224992877822247399757570883150443018399450201646131813 : Int) = (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757 : Int) * 1282506451733 * 19802257447350477485365988744396007492768826005700673062051561714223840131774881728729612236583394438544307072202668525583269398799003759318111761 := rfl
  have hBridge31 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) = N3.frac (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757) (25396522935104834941820038657454539457762628696207225439301644547600488163520050713448748035305547336326224992877822247399757570883150443018399450201646131813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1282506451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182994823957 : Int) * (182994823957 : Int) * (1644822798736769858703289 : Int) = (33487105595053421137849 : Int) * 1282506451733 * 1282506451733 := rfl
  have hBridge36 : (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) = N3.frac (33487105595053421137849) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G026082P08LogY ^ 2) = (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogY) := pow_two q11EdgeS002G026082P08LogY
  have hBridge38 : (q11EdgeS002G026082P08LogY ^ 2) = N3.frac (33487105595053421137849) (1644822798736769858703289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1644822798736769858703289 - (33487105595053421137849 : Int) * 1) * (1644822798736769858703289 : Int) = (1611335693141716437565440 : Int) * 1 * 1644822798736769858703289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2)) = N3.frac (1611335693141716437565440) (1644822798736769858703289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25396522935104834941820038657454539457762628696207225439301644547600488163520050713448748035305547336326224992877822247399757570883150443018399450201646131813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1644822798736769858703289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24879472681467661918559441114485366294691117948392531154408677443649595055558427825993613684525486497081196359051920441507319060291106790036570572807712276480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1611335693141716437565440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757 : Int) * 1644822798736769858703289 * (24879472681467661918559441114485366294691117948392531154408677443649595055558427825993613684525486497081196359051920441507319060291106790036570572807712276480 : Int) = (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757 : Int) * 25396522935104834941820038657454539457762628696207225439301644547600488163520050713448748035305547336326224992877822247399757570883150443018399450201646131813 * (1611335693141716437565440 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))) = N3.frac (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757) (24879472681467661918559441114485366294691117948392531154408677443649595055558427825993613684525486497081196359051920441507319060291106790036570572807712276480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24879472681467661918559441114485366294691117948392531154408677443649595055558427825993613684525486497081196359051920441507319060291106790036570572807712276480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757 : Int) * (12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 : Int) = (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757 : Int) * 1 * 24879472681467661918559441114485366294691117948392531154408677443649595055558427825993613684525486497081196359051920441507319060291106790036570572807712276480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2)))) = N3.frac (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757) (12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G026082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G026082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G026082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465501275691 : Int) * 549755813888 - (732750637845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G026082P08LogUp - q11EdgeS002G026082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465501275690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732750637845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1465501275690 : Int) = (1 : Int) * 1099511627776 * (732750637845 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G026082P08LogUp - q11EdgeS002G026082P08LogDown) / q11EdgeS002G026082P08LogDown) = N3.frac (1) (1465501275690) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1397489497095428414053889402479620055208889653036604109348079781416474969079342440156198950414827423334699184511970312755539983487529448 : Int) * 12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 - (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757 : Int) * 4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855) * (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) = (75060823576598637821637291183038604465623553626290400582723835630793355120897662731639814849464562263469534748862523978102043677866591773929401740797316974007 : Int) * 4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 * 12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) = N3.frac (75060823576598637821637291183038604465623553626290400582723835630793355120897662731639814849464562263469534748862523978102043677866591773929401740797316974007) (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G026082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((75060823576598637821637291183038604465623553626290400582723835630793355120897662731639814849464562263469534748862523978102043677866591773929401740797316974007 : Int) * 1 + (0 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) * (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) = (75060823576598637821637291183038604465623553626290400582723835630793355120897662731639814849464562263469534748862523978102043677866591773929401740797316974007 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) + ((q11EdgeS002G026082P08LogK : Rat) * L2.lo)) = N3.frac (75060823576598637821637291183038604465623553626290400582723835630793355120897662731639814849464562263469534748862523978102043677866591773929401740797316974007) (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1397489497095428414053889402479620055208889653036604109348079781416474969079342440156198950414827423334699184511970312755539983487529448 : Int) * 12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 + (258050363659965887721608477177952068450123040941506625799348014754834632009439057089932291790771409339204883337345669857187839442046741813342726757 : Int) * 4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855) * (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) = (75060823587436753095355858467346160507097540501195568302267113914365971740600717276036255247241718518681933941109129078270561811868481030495364896957711497801 : Int) * 4863687888264912272002369646643598371445870088279103119955892801238502478457525846659824254499689896369327528400185417267264841044281855 * 12439736340733830959279720557242683147345558974196265577204338721824797527779213912996806842262743248540598179525960220753659530145553395018285286403856138240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) = N3.frac (75060823587436753095355858467346160507097540501195568302267113914365971740600717276036255247241718518681933941109129078270561811868481030495364896957711497801) (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465501275690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((75060823587436753095355858467346160507097540501195568302267113914365971740600717276036255247241718518681933941109129078270561811868481030495364896957711497801 : Int) * 1465501275690 + (1 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) * (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) = (75060823587615009141589877457362665971134552393872849345581660097366907203374487485666036734486336383302168598790604413711554303111139301929227971560644524617 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 * 1465501275690 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) + ((q11EdgeS002G026082P08LogUp - q11EdgeS002G026082P08LogDown) / q11EdgeS002G026082P08LogDown)) = N3.frac (75060823587615009141589877457362665971134552393872849345581660097366907203374487485666036734486336383302168598790604413711554303111139301929227971560644524617) (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G026082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((75060823587615009141589877457362665971134552393872849345581660097366907203374487485666036734486336383302168598790604413711554303111139301929227971560644524617 : Int) * 1 + (0 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) * (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Int) = (75060823587615009141589877457362665971134552393872849345581660097366907203374487485666036734486336383302168598790604413711554303111139301929227971560644524617 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) + ((q11EdgeS002G026082P08LogUp - q11EdgeS002G026082P08LogDown) / q11EdgeS002G026082P08LogDown)) + ((q11EdgeS002G026082P08LogK : Rat) * L2.hi)) = N3.frac (75060823587615009141589877457362665971134552393872849345581660097366907203374487485666036734486336383302168598790604413711554303111139301929227971560644524617) (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315924045074 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 ≤ (75060823576598637821637291183038604465623553626290400582723835630793355120897662731639814849464562263469534748862523978102043677866591773929401740797316974007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121043174152851768216370374072506389316355541355042659782911123624687413611429978551220626075279529370111288182096426588123180805367662333006248504219215593472 rfl
  have hInt114 : (75060823576598637821637291183038604465623553626290400582723835630793355120897662731639814849464562263469534748862523978102043677866591773929401740797316974007 : Int) * 1099511627776 < ((315924045074 : Int)+1) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140191289002558681928503757629589956777901197103078917338379989533633334471933513621712317612238078849241273587948738047703669327688958962377742510261763309567 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) + ((q11EdgeS002G026082P08LogK : Rat) * L2.lo))) = N3.frac (315924045074) 1099511627776 := root129_rdn_cert (315924045074 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315924045121 : Int)-1) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 < (75060823587615009141589877457362665971134552393872849345581660097366907203374487485666036734486336383302168598790604413711554303111139301929227971560644524617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216886231189880903175284455824013918596653711819374101103885069776341192871971373183951192150038480299714867048091035609488045264448959177071544015562307796991 rfl
  have hInt118 : (75060823587615009141589877457362665971134552393872849345581660097366907203374487485666036734486336383302168598790604413711554303111139301929227971560644524617 : Int) * 1099511627776 ≤ (315924045121 : Int) * 261234463155410450144874131702096346094256738458121577121291113158320748083363492172932943687517608219352561770045164635826850133056621295383991014480978903040 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44348231965529546969589675878082427497603026638747476017406043381979555211392118988981751537479127919637694721954129026338804868607662118312446998918671106048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) + ((q11EdgeS002G026082P08LogUp - q11EdgeS002G026082P08LogDown) / q11EdgeS002G026082P08LogDown)) + ((q11EdgeS002G026082P08LogK : Rat) * L2.hi))) = N3.frac (315924045121) 1099511627776 := root129_rup_cert (315924045121 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G026082P08LogPositive.lo = N3.frac (157962022537) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G026082P08LogPositive.hi = N3.frac (315924045121) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315924045074 : Int) * 549755813888 = (157962022537 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) + ((q11EdgeS002G026082P08LogK : Rat) * L2.lo))) = q11EdgeS002G026082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315924045121 : Int) * 1099511627776 = (315924045121 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P08LogY * q11EdgeS002G026082P08LogP6) / ((1 : Rat) - (q11EdgeS002G026082P08LogY ^ 2))))) + ((q11EdgeS002G026082P08LogUp - q11EdgeS002G026082P08LogDown) / q11EdgeS002G026082P08LogDown)) + ((q11EdgeS002G026082P08LogK : Rat) * L2.hi))) = q11EdgeS002G026082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G026082P08LogValue : QI := ⟨((157962022537 : Rat) / 549755813888), ((315924045121 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P08LogValue_exact : logI q11EdgeS002G026082P08LogArgument = q11EdgeS002G026082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P08LogArgument q11EdgeS002G026082P08LogK q11EdgeS002G026082P08LogPositive q11EdgeS002G026082P08LogValue q11EdgeS002G026082P08LogK_exact q11EdgeS002G026082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P08LogArgument = N3.frac (33769790955660192075710378046167034017829041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (33769790955660192075710378046167034017829041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33769790955660192075710378046167034017829040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P08LogPositive.lo = N3.frac (157962022537) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G026082P08LogPositive.hi = N3.frac (315924045121) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082P08LogValue.lo = N3.frac (157962022537) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G026082P08LogValue.hi = N3.frac (315924045121) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (157962022537 : Int) * 549755813888 = (157962022537 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G026082P08LogPositive.lo = q11EdgeS002G026082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315924045121 : Int) * 1099511627776 = (315924045121 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082P08LogPositive.hi = q11EdgeS002G026082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P08AtanMagnitude : Rat := ((5735078271785324596679 : Rat) / 937373016550000000000)
def q11EdgeS002G026082P08AtanReduced : Rat := ((937373016550000000000 : Rat) / 5735078271785324596679)
def q11EdgeS002G026082P08AtanRatio : Rat := ((-1985586205585324596679 : Rat) / 23877686103691298386716)
def q11EdgeS002G026082P08AtanDown : Rat := ((-91431603193 : Rat) / 1099511627776)
def q11EdgeS002G026082P08AtanUp : Rat := ((-11428950399 : Rat) / 137438953472)
def q11EdgeS002G026082P08AtanIndex : Nat := 1
theorem q11EdgeS002G026082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P08AtanArgument = q11EdgeS002G026082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P08AtanArgument = N3.frac (5735078271785324596679) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (5735078271785324596679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5735078271785324596679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P08AtanMagnitude = N3.frac (5735078271785324596679) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5735078271785324596679 : Int) * 937373016550000000000 = (5735078271785324596679 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082P08AtanArgument = q11EdgeS002G026082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P08AtanMagnitude = q11EdgeS002G026082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P08AtanMagnitude = N3.frac (5735078271785324596679) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (5735078271785324596679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4797705255235324596678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (5735078271785324596679 : Int) = (937373016550000000000 : Int) * 1 * (5735078271785324596679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P08AtanMagnitude) = N3.frac (937373016550000000000) (5735078271785324596679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P08AtanReduced = N3.frac (937373016550000000000) (5735078271785324596679) := rfl
  have hInt14 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 5735078271785324596679 = (937373016550000000000 : Int) * 5735078271785324596679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P08AtanMagnitude) = q11EdgeS002G026082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P08AtanIndex_exact : atIdx q11EdgeS002G026082P08AtanReduced = q11EdgeS002G026082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P08AtanReduced = N3.frac (937373016550000000000) (5735078271785324596679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5735078271785324596679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5735078271785324596678 rfl
  have hInt12 : (1 : Int) * 5735078271785324596679 ≤ (937373016550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1763905860614675403321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G026082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5735078271785324596679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5735078271785324596678 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (937373016550000000000 : Int) * 8 < (3 : Int) * 5735078271785324596679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9706250682955973790036 rfl
  have hBridge25 : q11EdgeS002G026082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G026082P08AtanIndex]
theorem q11EdgeS002G026082P08AtanRatio_exact : (q11EdgeS002G026082P08AtanReduced - (q11EdgeS002G026082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P08AtanReduced * ((q11EdgeS002G026082P08AtanIndex : Rat) / 4)) = q11EdgeS002G026082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P08AtanReduced = N3.frac (937373016550000000000) (5735078271785324596679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G026082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G026082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G026082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22940313087141298386716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 4 - (1 : Int) * 5735078271785324596679) * (22940313087141298386716 : Int) = (-1985586205585324596679 : Int) * 5735078271785324596679 * 4 := rfl
  have hBridge16 : (q11EdgeS002G026082P08AtanReduced - ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1985586205585324596679) (22940313087141298386716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (1 : Int) * (5735078271785324596679 : Int) = (234343254137500000000 : Int) * 5735078271785324596679 * 4 := rfl
  have hBridge22 : (q11EdgeS002G026082P08AtanReduced * ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (234343254137500000000) (5735078271785324596679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5735078271785324596679 + (234343254137500000000 : Int) * 1) * (5735078271785324596679 : Int) = (5969421525922824596679 : Int) * 1 * 5735078271785324596679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P08AtanReduced * ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5969421525922824596679) (5735078271785324596679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22940313087141298386716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5735078271785324596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23877686103691298386716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5969421525922824596679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1985586205585324596679 : Int) * 5735078271785324596679 * (23877686103691298386716 : Int) = (-1985586205585324596679 : Int) * 22940313087141298386716 * (5969421525922824596679 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P08AtanReduced - ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P08AtanReduced * ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1985586205585324596679) (23877686103691298386716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P08AtanRatio = N3.frac (-1985586205585324596679) (23877686103691298386716) := rfl
  have hInt35 : (23877686103691298386716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23877686103691298386716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1985586205585324596679 : Int) * 23877686103691298386716 = (-1985586205585324596679 : Int) * 23877686103691298386716 := rfl
  have hBridge38 : ((q11EdgeS002G026082P08AtanReduced - ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P08AtanReduced * ((q11EdgeS002G026082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P08AtanDown_exact : rdn q11EdgeS002G026082P08AtanRatio = q11EdgeS002G026082P08AtanDown := by
  have hBridge1 : q11EdgeS002G026082P08AtanRatio = N3.frac (-1985586205585324596679) (23877686103691298386716) := rfl
  have hInt2 : 0 < (23877686103691298386716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-91431603193 : Int) * 23877686103691298386716 ≤ (-1985586205585324596679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7021416509320400628284 rfl
  have hInt4 : (-1985586205585324596679 : Int) * 1099511627776 < ((-91431603193 : Int)+1) * 23877686103691298386716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16856269594370897758431 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P08AtanRatio) = N3.frac (-91431603193) 1099511627776 := root129_rdn_cert (-91431603193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91431603193 : Int) * 1099511627776 = (-91431603193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P08AtanRatio) = q11EdgeS002G026082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P08AtanUp_exact : rup q11EdgeS002G026082P08AtanRatio = q11EdgeS002G026082P08AtanUp := by
  have hBridge1 : q11EdgeS002G026082P08AtanRatio = N3.frac (-1985586205585324596679) (23877686103691298386716) := rfl
  have hInt2 : 0 < (23877686103691298386716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-91431603192 : Int)-1) * 23877686103691298386716 < (-1985586205585324596679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7021416509320400628283 rfl
  have hInt4 : (-1985586205585324596679 : Int) * 1099511627776 ≤ (-91431603192 : Int) * 23877686103691298386716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16856269594370897758432 rfl
  have hBridge5 : (rup q11EdgeS002G026082P08AtanRatio) = N3.frac (-91431603192) 1099511627776 := root129_rup_cert (-91431603192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P08AtanUp = N3.frac (-11428950399) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91431603192 : Int) * 137438953472 = (-11428950399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P08AtanRatio) = q11EdgeS002G026082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P08AtanH0 : Rat := ((1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G026082P08AtanH1 : Rat := ((350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G026082P08AtanH2 : Rat := ((174058508915868879971971271223253735330905680232833253814805386206547267459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G026082P08AtanH3 : Rat := ((143914879519103745562977372353867747335243791638239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G026082P08AtanH4 : Rat := ((13222946373198941051610695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P08AtanP1 : Rat := ((8359738062442207795249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082P08AtanP2 : Rat := ((69885220472644998518707883869054981506972001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082P08AtanP3 : Rat := ((584222137587335813196474538350039437080549090317360618084183823249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082P08AtanP4 : Rat := ((4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082P08AtanP5 : Rat := ((40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082P08AtanP6 : Rat := ((341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082P08AtanH6_exact : hsum (-q11EdgeS002G026082P08AtanDown ^ 2) 6 0 = q11EdgeS002G026082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge8 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (-8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P08AtanH5_exact : hsum (-q11EdgeS002G026082P08AtanDown ^ 2) 5 1 = q11EdgeS002G026082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge8 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (-8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8359738062442207795249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH6)) = q11EdgeS002G026082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P08AtanDown ^ 2) 5 0 q11EdgeS002G026082P08AtanH6 q11EdgeS002G026082P08AtanH5 q11EdgeS002G026082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b29d53eecb3569f : q11EdgeS002G026082P08AtanH4 = N3.frac (13222946373198941051610695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanH4_exact : hsum (-q11EdgeS002G026082P08AtanDown ^ 2) 4 2 = q11EdgeS002G026082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge8 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (-8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P08AtanH4 = N3.frac (13222946373198941051610695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b29d53eecb3569f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8359738062442207795249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8359738062442207795249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH5) = N3.frac (-8359738062442207795249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8359738062442207795249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13222946373198941051610695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH5)) = N3.frac (13222946373198941051610695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13222946373198941051610695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13222946373198941051610695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH5)) = q11EdgeS002G026082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P08AtanDown ^ 2) 4 1 q11EdgeS002G026082P08AtanH5 q11EdgeS002G026082P08AtanH4 q11EdgeS002G026082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a1b89c2fef9ed4f : q11EdgeS002G026082P08AtanH3 = N3.frac (143914879519103745562977372353867747335243791638239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanH3_exact : hsum (-q11EdgeS002G026082P08AtanDown ^ 2) 3 3 = q11EdgeS002G026082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge8 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (-8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P08AtanH3 = N3.frac (143914879519103745562977372353867747335243791638239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a1b89c2fef9ed4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P08AtanH4 = N3.frac (13222946373198941051610695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b29d53eecb3569f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8359738062442207795249 : Int) * (13222946373198941051610695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-110540368093663334169632297863467372956218588055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH4) = N3.frac (-110540368093663334169632297863467372956218588055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-110540368093663334169632297863467372956218588055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143914879519103745562977372353867747335243791638239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH4)) = N3.frac (143914879519103745562977372353867747335243791638239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143914879519103745562977372353867747335243791638239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143914879519103745562977372353867747335243791638239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH4)) = q11EdgeS002G026082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P08AtanDown ^ 2) 3 2 q11EdgeS002G026082P08AtanH4 q11EdgeS002G026082P08AtanH3 q11EdgeS002G026082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9fb18b913bf2d0c : q11EdgeS002G026082P08AtanH2 = N3.frac (174058508915868879971971271223253735330905680232833253814805386206547267459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanH2_exact : hsum (-q11EdgeS002G026082P08AtanDown ^ 2) 2 4 = q11EdgeS002G026082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge8 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (-8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P08AtanH2 = N3.frac (174058508915868879971971271223253735330905680232833253814805386206547267459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9fb18b913bf2d0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P08AtanH3 = N3.frac (143914879519103745562977372353867747335243791638239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a1b89c2fef9ed4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8359738062442207795249 : Int) * (143914879519103745562977372353867747335243791638239 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-171870099438233731355036270059039547203045111570604607846725544284418073 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH3) = N3.frac (-171870099438233731355036270059039547203045111570604607846725544284418073) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-171870099438233731355036270059039547203045111570604607846725544284418073 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174058508915868879971971271223253735330905680232833253814805386206547267459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH3)) = N3.frac (174058508915868879971971271223253735330905680232833253814805386206547267459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174058508915868879971971271223253735330905680232833253814805386206547267459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174058508915868879971971271223253735330905680232833253814805386206547267459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH3)) = q11EdgeS002G026082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P08AtanDown ^ 2) 2 3 q11EdgeS002G026082P08AtanH3 q11EdgeS002G026082P08AtanH2 q11EdgeS002G026082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07105901b14d727c : q11EdgeS002G026082P08AtanH1 = N3.frac (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanH1_exact : hsum (-q11EdgeS002G026082P08AtanDown ^ 2) 1 5 = q11EdgeS002G026082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge8 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (-8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P08AtanH1 = N3.frac (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07105901b14d727c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P08AtanH2 = N3.frac (174058508915868879971971271223253735330905680232833253814805386206547267459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9fb18b913bf2d0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8359738062442207795249 : Int) * (174058508915868879971971271223253735330905680232833253814805386206547267459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1455083542075925461175012515857135979493449213535200750321067080343578893767503547329749912502291 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH2) = N3.frac (-1455083542075925461175012515857135979493449213535200750321067080343578893767503547329749912502291) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1455083542075925461175012515857135979493449213535200750321067080343578893767503547329749912502291 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH2)) = N3.frac (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH2)) = q11EdgeS002G026082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P08AtanDown ^ 2) 1 4 q11EdgeS002G026082P08AtanH2 q11EdgeS002G026082P08AtanH1 q11EdgeS002G026082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d314dd8cfe0bf248 : q11EdgeS002G026082P08AtanH0 = N3.frac (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanH0_exact : hsum (-q11EdgeS002G026082P08AtanDown ^ 2) 0 6 = q11EdgeS002G026082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge8 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (-8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P08AtanH0 = N3.frac (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d314dd8cfe0bf248
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P08AtanH1 = N3.frac (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07105901b14d727c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8359738062442207795249 : Int) * (350982777384874238134003569002118962929952796975312506290940798210322675860038187206458994432032749 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2934124083366013311769817306997233571123417702344347220759086095877189327607420813848254269665225194145907206916654609501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH1) = N3.frac (-2934124083366013311769817306997233571123417702344347220759086095877189327607420813848254269665225194145907206916654609501) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2934124083366013311769817306997233571123417702344347220759086095877189327607420813848254269665225194145907206916654609501 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH1)) = N3.frac (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P08AtanDown ^ 2)) * q11EdgeS002G026082P08AtanH1)) = q11EdgeS002G026082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P08AtanDown ^ 2) 0 5 q11EdgeS002G026082P08AtanH1 q11EdgeS002G026082P08AtanH0 q11EdgeS002G026082P08AtanH1_exact hBridge33
theorem q11EdgeS002G026082P08AtanP0_exact : (q11EdgeS002G026082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_137256595e38eb45 : q11EdgeS002G026082P08AtanP1 = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanP1_exact : (q11EdgeS002G026082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P08AtanP1 = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_137256595e38eb45
  have hBridge2 : q11EdgeS002G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge10 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8359738062442207795249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08AtanP0 * (q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8359738062442207795249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8359738062442207795249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P08AtanP0 * (q11EdgeS002G026082P08AtanDown ^ 2)) = q11EdgeS002G026082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08AtanDown ^ 2) 0 q11EdgeS002G026082P08AtanP0 q11EdgeS002G026082P08AtanP1 q11EdgeS002G026082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1f8d125cf13f149 : q11EdgeS002G026082P08AtanP2 = N3.frac (69885220472644998518707883869054981506972001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanP2_exact : (q11EdgeS002G026082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P08AtanP2 = N3.frac (69885220472644998518707883869054981506972001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1f8d125cf13f149
  have hBridge2 : q11EdgeS002G026082P08AtanP1 = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_137256595e38eb45
  have hBridge3 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge10 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8359738062442207795249 : Int) * (8359738062442207795249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (69885220472644998518707883869054981506972001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08AtanP1 * (q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (69885220472644998518707883869054981506972001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69885220472644998518707883869054981506972001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (69885220472644998518707883869054981506972001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P08AtanP1 * (q11EdgeS002G026082P08AtanDown ^ 2)) = q11EdgeS002G026082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08AtanDown ^ 2) 1 q11EdgeS002G026082P08AtanP1 q11EdgeS002G026082P08AtanP2 q11EdgeS002G026082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f8b3e477850e56a : q11EdgeS002G026082P08AtanP3 = N3.frac (584222137587335813196474538350039437080549090317360618084183823249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanP3_exact : (q11EdgeS002G026082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P08AtanP3 = N3.frac (584222137587335813196474538350039437080549090317360618084183823249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f8b3e477850e56a
  have hBridge2 : q11EdgeS002G026082P08AtanP2 = N3.frac (69885220472644998518707883869054981506972001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1f8d125cf13f149
  have hBridge3 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge10 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69885220472644998518707883869054981506972001 : Int) * (8359738062442207795249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (584222137587335813196474538350039437080549090317360618084183823249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08AtanP2 * (q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (584222137587335813196474538350039437080549090317360618084183823249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584222137587335813196474538350039437080549090317360618084183823249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (584222137587335813196474538350039437080549090317360618084183823249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P08AtanP2 * (q11EdgeS002G026082P08AtanDown ^ 2)) = q11EdgeS002G026082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08AtanDown ^ 2) 2 q11EdgeS002G026082P08AtanP2 q11EdgeS002G026082P08AtanP3 q11EdgeS002G026082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_02282ddf0a477b27 : q11EdgeS002G026082P08AtanP4 = N3.frac (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanP4_exact : (q11EdgeS002G026082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P08AtanP4 = N3.frac (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02282ddf0a477b27
  have hBridge2 : q11EdgeS002G026082P08AtanP3 = N3.frac (584222137587335813196474538350039437080549090317360618084183823249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f8b3e477850e56a
  have hBridge3 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge10 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584222137587335813196474538350039437080549090317360618084183823249 : Int) * (8359738062442207795249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08AtanP3 * (q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P08AtanP3 * (q11EdgeS002G026082P08AtanDown ^ 2)) = q11EdgeS002G026082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08AtanDown ^ 2) 3 q11EdgeS002G026082P08AtanP3 q11EdgeS002G026082P08AtanP4 q11EdgeS002G026082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e7a44530de83298 : q11EdgeS002G026082P08AtanP5 = N3.frac (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanP5_exact : (q11EdgeS002G026082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P08AtanP5 = N3.frac (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e7a44530de83298
  have hBridge2 : q11EdgeS002G026082P08AtanP4 = N3.frac (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02282ddf0a477b27
  have hBridge3 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge10 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4883944040510199630152443784596094886226656427869105888829749640051212650194571797944001 : Int) * (8359738062442207795249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08AtanP4 * (q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P08AtanP4 * (q11EdgeS002G026082P08AtanDown ^ 2)) = q11EdgeS002G026082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08AtanDown ^ 2) 4 q11EdgeS002G026082P08AtanP4 q11EdgeS002G026082P08AtanP5 q11EdgeS002G026082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa1b355efa569147 : q11EdgeS002G026082P08AtanP6 = N3.frac (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanP6_exact : (q11EdgeS002G026082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P08AtanP6 = N3.frac (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa1b355efa569147
  have hBridge2 : q11EdgeS002G026082P08AtanP5 = N3.frac (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e7a44530de83298
  have hBridge3 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91431603193 : Int) * (-91431603193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8359738062442207795249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P08AtanDown ^ 2) = (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanDown) := pow_two q11EdgeS002G026082P08AtanDown
  have hBridge10 : (q11EdgeS002G026082P08AtanDown ^ 2) = N3.frac (8359738062442207795249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40828492890290903873677215287949871104708191886667815288619410018127248106135151658555638369902512593375851249 : Int) * (8359738062442207795249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P08AtanP5 * (q11EdgeS002G026082P08AtanDown ^ 2)) = N3.frac (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P08AtanP5 * (q11EdgeS002G026082P08AtanDown ^ 2)) = q11EdgeS002G026082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P08AtanDown ^ 2) 5 q11EdgeS002G026082P08AtanP5 q11EdgeS002G026082P08AtanP6 q11EdgeS002G026082P08AtanP5_exact hBridge19
def q11EdgeS002G026082P08AtanSeries : QI := ⟨((-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031 : Rat) / (6435 * 2 ^ 520)), ((-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G026082P08AtanShifted : QI := ⟨((341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057 : Rat) / (613689422607421875 * 2 ^ 520)), ((341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS002G026082P08AtanPositive : QI := ⟨((2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161 : Rat) / (613689422607421875 * 2 ^ 520)), ((2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS002G026082P08AtanValue : QI := ⟨((1548973660565 : Rat) / 1099511627776), ((1548973660567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0abc751253659139 : q11EdgeS002G026082P08AtanSeries.lo = N3.frac (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a41bd36eb336a585 : q11EdgeS002G026082P08AtanSeries.hi = N3.frac (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanSeries_exact : atser q11EdgeS002G026082P08AtanRatio = q11EdgeS002G026082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P08AtanRatio q11EdgeS002G026082P08AtanDown q11EdgeS002G026082P08AtanUp q11EdgeS002G026082P08AtanH0 q11EdgeS002G026082P08AtanP6 q11EdgeS002G026082P08AtanSeries
    q11EdgeS002G026082P08AtanDown_exact q11EdgeS002G026082P08AtanUp_exact q11EdgeS002G026082P08AtanH0_exact q11EdgeS002G026082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P08AtanDown = N3.frac (-91431603193) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P08AtanUp = N3.frac (-11428950399) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G026082P08AtanH0 = N3.frac (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d314dd8cfe0bf248
  have hBridge7 : q11EdgeS002G026082P08AtanP6 = N3.frac (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa1b355efa569147
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-91431603193 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91431603192 rfl
  have hBridge11 : q11EdgeS002G026082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-91431603193 : Int) * (1275279565569653738567910172834493644222080949748121291630417295391743383570728970527826195604003001366626162919593354611619 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-116600855199306005627150123005871470941593822566094799233586946161262148535122086683049596481336003383334400041236429963769285035299467 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanH0) = N3.frac (-116600855199306005627150123005871470941593822566094799233586946161262148535122086683049596481336003383334400041236429963769285035299467) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G026082P08AtanDown) = N3.frac (91431603193) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-91431603193) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (91431603193 : Int) * (341315506047115937189517668785061022400793288296623267376369801636550429857358636545115634190929804247630771170897731860818872916001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31207023912517896331178291131418101806440216143954509464567385888061200908051594447684521107645637461686542580074105409082104692501298252391193 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G026082P08AtanDown) * q11EdgeS002G026082P08AtanP6) = N3.frac (31207023912517896331178291131418101806440216143954509464567385888061200908051594447684521107645637461686542580074105409082104692501298252391193) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31207023912517896331178291131418101806440216143954509464567385888061200908051594447684521107645637461686542580074105409082104692501298252391193 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31207023912517896331178291131418101806440216143954509464567385888061200908051594447684521107645637461686542580074105409082104692501298252391193 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G026082P08AtanDown) * q11EdgeS002G026082P08AtanP6) / (13 : Rat)) = N3.frac (31207023912517896331178291131418101806440216143954509464567385888061200908051594447684521107645637461686542580074105409082104692501298252391193) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-116600855199306005627150123005871470941593822566094799233586946161262148535122086683049596481336003383334400041236429963769285035299467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31207023912517896331178291131418101806440216143954509464567385888061200908051594447684521107645637461686542580074105409082104692501298252391193 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanH0) - (((-q11EdgeS002G026082P08AtanDown) * q11EdgeS002G026082P08AtanP6) / (13 : Rat))) = N3.frac (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-116600855199306005627150123005871470941593822566094799233586946161262148535122086683049596481336003383334400041236429963769285035299467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31207023912517896331178291131418101806440216143954509464567385888061200908051594447684521107645637461686542580074105409082104692501298252391193 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1832503197714624762836026382552063643153425198267629058951750227401989979391907721285159106134658919153046870448817963875723325637479636851125702218557693665961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanH0) + (((-q11EdgeS002G026082P08AtanDown) * q11EdgeS002G026082P08AtanP6) / (13 : Rat))) = N3.frac (-1832503197714624762836026382552063643153425198267629058951750227401989979391907721285159106134658919153046870448817963875723325637479636851125702218557693665961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11428950399 : Int) * 1099511627776 - (-91431603193 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G026082P08AtanUp - q11EdgeS002G026082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1832503197714624762836026382552063643153425198267629058951750227401989979391907721285159106134658919153046870448817963875723325637479636851125702218557693665961 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanH0) + (((-q11EdgeS002G026082P08AtanDown) * q11EdgeS002G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P08AtanUp - q11EdgeS002G026082P08AtanDown)) = N3.frac (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G026082P08AtanSeries.lo = N3.frac (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0abc751253659139
  have hBridge53 : q11EdgeS002G026082P08AtanSeries.hi = N3.frac (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a41bd36eb336a585
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanH0) - (((-q11EdgeS002G026082P08AtanDown) * q11EdgeS002G026082P08AtanP6) / (13 : Rat))) = q11EdgeS002G026082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G026082P08AtanDown * q11EdgeS002G026082P08AtanH0) + (((-q11EdgeS002G026082P08AtanDown) * q11EdgeS002G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P08AtanUp - q11EdgeS002G026082P08AtanDown)) = q11EdgeS002G026082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_72ecb30c2c25cb9f : q11EdgeS002G026082P08AtanShifted.lo = N3.frac (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73368399739ac311 : q11EdgeS002G026082P08AtanShifted.hi = N3.frac (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanShifted_exact : atanS q11EdgeS002G026082P08AtanReduced = q11EdgeS002G026082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P08AtanReduced q11EdgeS002G026082P08AtanRatio q11EdgeS002G026082P08AtanIndex q11EdgeS002G026082P08AtanSeries q11EdgeS002G026082P08AtanShifted
    q11EdgeS002G026082P08AtanIndex_exact q11EdgeS002G026082P08AtanRatio_exact q11EdgeS002G026082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G026082P08AtanSeries.lo = N3.frac (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0abc751253659139
  have hBridge9 : q11EdgeS002G026082P08AtanSeries.hi = N3.frac (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a41bd36eb336a585
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1832503197714655657789699775269431509661645302188417434765732742366359901103936901874058077213162126828943439629905033552877599001834628134771278503827560947031 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G026082P08AtanSeries.lo) = N3.frac (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1832503197694536310914742972543123064979706173090136829903701138046211304356718454145853914369184749379833299614404477573957074019147429127629482102611716383401 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G026082P08AtanSeries.hi) = N3.frac (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G026082P08AtanShifted.lo = N3.frac (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72ecb30c2c25cb9f
  have hBridge21 : q11EdgeS002G026082P08AtanShifted.hi = N3.frac (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73368399739ac311
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G026082P08AtanSeries.lo) = q11EdgeS002G026082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G026082P08AtanSeries.hi) = q11EdgeS002G026082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G026082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7fe88bedf60014d3 : q11EdgeS002G026082P08AtanPositive.lo = N3.frac (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8aea0542abf2c4b : q11EdgeS002G026082P08AtanPositive.hi = N3.frac (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P08AtanPositive_exact : atanP q11EdgeS002G026082P08AtanMagnitude = q11EdgeS002G026082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P08AtanMagnitude q11EdgeS002G026082P08AtanReduced q11EdgeS002G026082P08AtanShifted q11EdgeS002G026082P08AtanPositive
    q11EdgeS002G026082P08AtanReduced_exact q11EdgeS002G026082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P08AtanMagnitude = N3.frac (5735078271785324596679) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (5735078271785324596679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4797705255235324596678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P08AtanShifted.lo = N3.frac (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72ecb30c2c25cb9f
  have hBridge24 : q11EdgeS002G026082P08AtanShifted.hi = N3.frac (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73368399739ac311
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (341268511764425299012669282146102806734786721122048958411752007476671254421519902583752727118788564803079275004264868250581417412010345509352099259603544085317477346263799719 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P08AtanShifted.hi) = N3.frac (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (341268511762506568570704963329989437918616251767384215921445113128853760309822532046179567592999180519582531677776657950116841954772016735032386010969775892400233973150804057 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P08AtanShifted.lo) = N3.frac (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P08AtanPositive.lo = N3.frac (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe88bedf60014d3
  have hBridge46 : q11EdgeS002G026082P08AtanPositive.hi = N3.frac (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8aea0542abf2c4b
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P08AtanShifted.hi) = q11EdgeS002G026082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P08AtanShifted.lo) = q11EdgeS002G026082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P08AtanValue_exact : atanI q11EdgeS002G026082P08AtanArgument = q11EdgeS002G026082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P08AtanArgument q11EdgeS002G026082P08AtanMagnitude q11EdgeS002G026082P08AtanPositive q11EdgeS002G026082P08AtanValue
    q11EdgeS002G026082P08AtanMagnitude_exact q11EdgeS002G026082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P08AtanArgument = N3.frac (5735078271785324596679) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (5735078271785324596679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5735078271785324596679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P08AtanPositive.lo = N3.frac (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe88bedf60014d3
  have hBridge10 : q11EdgeS002G026082P08AtanPositive.hi = N3.frac (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8aea0542abf2c4b
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1548973660565 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 430858145652410513620114098560109613559101400602752188291732999664164923696941251645665382775804586386603141522648994048656689057815490540436387727608278410422456737842855936 rfl
  have hInt13 : (2967499056587074262412040521834668401397989395153940549857931182047988339033437476360333836838338199695017414423999859522308470510808525263091296737341447935180368329757059161 : Int) * 1099511627776 < ((1548973660565 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1675568710528756779733373471348450440892307756025960003740764995705697174289466824421718921635914738739992439713435911645774615529461759889380519776155177589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P08AtanPositive.lo) = N3.frac (1548973660565) 1099511627776 := root129_rdn_cert (1548973660565 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1548973660567 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 434097732558999407836649382828506548740764822977845684932435281617318711679491907114697021453591695393339751727275922337802520747803177988329281498444995716188161206206332927 rfl
  have hInt17 : (2967499056588992992864536974931687606680927302358148092620495122178949394105297336874756306854059624358851079272546666448406023874227278565883166508911602380246696240388872103 : Int) * 1099511627776 ≤ (1548973660567 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1672329123622167885516838187080053505710644333650866507100062713752543386306916168952687282958127629733255829508808983356628783839474072441487626005318460283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS002G026082P08AtanPositive.hi) = N3.frac (1548973660567) 1099511627776 := root129_rup_cert (1548973660567 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P08AtanValue.lo = N3.frac (1548973660565) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G026082P08AtanValue.hi = N3.frac (1548973660567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1548973660565 : Int) * 1099511627776 = (1548973660565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P08AtanPositive.lo) = q11EdgeS002G026082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1548973660567 : Int) * 1099511627776 = (1548973660567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P08AtanPositive.hi) = q11EdgeS002G026082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P08 : EV := ⟨⟨((-784322271183 : Rat) / 1099511627776), ((-784322271155 : Rat) / 1099511627776)⟩, ⟨((157962022537 : Rat) / 1099511627776), ((315924045121 : Rat) / 2199023255552)⟩, ⟨((1548973660565 : Rat) / 1099511627776), ((1548973660567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G026082P08AtU_exact : edge q11EdgeS002G026082P08U q11EdgeS002G026082Y = q11EdgeS002G026082P08 := by
  refine q11Edge082_exact q11EdgeS002G026082P08U q11EdgeS002G026082Y q11EdgeS002G026082P08LogArgument q11EdgeS002G026082P08AtanArgument q11EdgeS002G026082P08LogValue q11EdgeS002G026082P08AtanValue q11EdgeS002G026082P08
    q11EdgeS002G026082P08LogArgument_exact q11EdgeS002G026082P08AtanArgument_exact q11EdgeS002G026082P08LogValue_exact q11EdgeS002G026082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P08U = N3.frac (5735078271785324596679) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (5735078271785324596679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5735078271785324596679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P08LogValue.lo = N3.frac (157962022537) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G026082P08LogValue.hi = N3.frac (315924045121) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (157962022537 : Int) * (1099511627776 : Int) = (157962022537 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.lo) = N3.frac (157962022537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (315924045121 : Int) * (2199023255552 : Int) = (315924045121 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.hi) = N3.frac (315924045121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P08AtanValue.lo = N3.frac (1548973660565) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G026082P08AtanValue.hi = N3.frac (1548973660567) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((157962022537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941549605239 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941549605239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5735078271785324596679 : Int) * (-941549605239 : Int) * (5534403579365202698955107860480000 : Int) = (-5399860682814238725756589340401281 : Int) * 5033510732905781605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5399860682814238725756589340401281) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (1548973660565 : Int) * (8647505592758129217117356032 : Int) = (2268697051187984105235546875 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.lo) = N3.frac (2268697051187984105235546875) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (325553151727364864644418109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5399860682814238725756589340401281 : Int) * 8647505592758129217117356032 + (2268697051187984105235546875 : Int) * 5534403579365202698955107860480000) * (325553151727364864644418109440000 : Int) = (-232229092356113464612108196494193 : Int) * 5534403579365202698955107860480000 * 8647505592758129217117356032 := rfl
  have hBridge57 : ((q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.lo)) = N3.frac (-232229092356113464612108196494193) (325553151727364864644418109440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((315924045121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883099210431 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1883099210431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5735078271785324596679 : Int) * (-1883099210431 : Int) * (11068807158730405397910215720960000 : Int) = (-10799721365358928772739268424758649 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10799721365358928772739268424758649) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (1548973660567 : Int) * (8647505592758129217117356032 : Int) = (2268697051190913395912265625 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.hi) = N3.frac (2268697051190913395912265625) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10799721365358928772739268424758649 : Int) * 8647505592758129217117356032 + (2268697051190913395912265625 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (-7895789139834559625971568424758649 : Int) * 11068807158730405397910215720960000 * 8647505592758129217117356032 := rfl
  have hBridge77 : ((q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.hi)) = N3.frac (-7895789139834559625971568424758649) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (325553151727364864644418109440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-784322271183 : Int) * 325553151727364864644418109440000 ≤ (-232229092356113464612108196494193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177255709015333733074050306015232 rfl
  have hInt80 : (-232229092356113464612108196494193 : Int) * 1099511627776 < ((-784322271183 : Int)+1) * 325553151727364864644418109440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148297442712031131570367803424767 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.lo))) = N3.frac (-784322271183) 1099511627776 := root129_rdn_cert (-784322271183 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-784322271155 : Int)-1) * 11068807158730405397910215720960000 < (-7895789139834559625971568424758649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7663417509413366235096810705125375 rfl
  have hInt84 : (-7895789139834559625971568424758649 : Int) * 1099511627776 ≤ (-784322271155 : Int) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3405389649317039162813405015834624 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.hi))) = N3.frac (-784322271155) 1099511627776 := root129_rup_cert (-784322271155 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P08.g.lo = N3.frac (-784322271183) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-784322271183 : Int) * 1099511627776 = (-784322271183 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.lo))) = q11EdgeS002G026082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P08.g.hi = N3.frac (-784322271155) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-784322271155 : Int) * 1099511627776 = (-784322271155 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P08AtanValue.hi))) = q11EdgeS002G026082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P08.l.lo = N3.frac (157962022537) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157962022537 : Int) * 1099511627776 = (157962022537 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.lo) = q11EdgeS002G026082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P08.l.hi = N3.frac (315924045121) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (315924045121 : Int) * 2199023255552 = (315924045121 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P08LogValue.hi) = q11EdgeS002G026082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P08.a.lo = N3.frac (1548973660565) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1548973660565 : Int) * 1099511627776 = (1548973660565 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G026082P08AtanValue.lo = q11EdgeS002G026082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P08.a.hi = N3.frac (1548973660567) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1548973660567 : Int) * 1099511627776 = (1548973660567 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G026082P08AtanValue.hi = q11EdgeS002G026082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P08_exact : edge (q11EdgeS002G026082X - pinnedEdge 8) q11EdgeS002G026082Y = q11EdgeS002G026082P08 := by
  rw [q11EdgeS002G026082P08U_exact]
  exact q11EdgeS002G026082P08AtU_exact

end Li2Lean.P0.Q11Data
end
