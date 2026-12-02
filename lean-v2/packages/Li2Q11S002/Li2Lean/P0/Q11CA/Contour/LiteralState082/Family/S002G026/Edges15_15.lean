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
def q11EdgeS002G026082E2U : Rat := ((1959945222105988392929 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082E2LogArgument : Rat := ((4720053445812138746531037809911672097199041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082E2AtanArgument : Rat := ((1959945222105988392929 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082E2U_exact : q11EdgeS002G026082X - 2 = q11EdgeS002G026082E2U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 1 - (2 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (1959945222105988392929 : Int) * 5033510732905781605000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082X - (2 : Rat)) = N3.frac (1959945222105988392929) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082E2U = N3.frac (1959945222105988392929) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1959945222105988392929 : Int) * 5033510732905781605000 = (1959945222105988392929 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X - (2 : Rat)) = q11EdgeS002G026082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082E2LogArgument_exact : q11EdgeS002G026082E2U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082E2LogArgument := by
  have hBridge1 : q11EdgeS002G026082E2U = N3.frac (1959945222105988392929) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959945222105988392929 : Int) * (1959945222105988392929 : Int) * (25336230298277698684051810035956376025000000 : Int) = (3841385273656092172628537809911672097199041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082E2U * q11EdgeS002G026082E2U) = N3.frac (3841385273656092172628537809911672097199041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2U ^ 2) = (q11EdgeS002G026082E2U * q11EdgeS002G026082E2U) := pow_two q11EdgeS002G026082E2U
  have hBridge8 : (q11EdgeS002G026082E2U ^ 2) = N3.frac (3841385273656092172628537809911672097199041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3841385273656092172628537809911672097199041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (4720053445812138746531037809911672097199041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082E2U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (4720053445812138746531037809911672097199041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082E2LogArgument = N3.frac (4720053445812138746531037809911672097199041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4720053445812138746531037809911672097199041 : Int) * 25336230298277698684051810035956376025000000 = (4720053445812138746531037809911672097199041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082E2U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082E2AtanArgument_exact : q11EdgeS002G026082E2U / q11EdgeS002G026082Y = q11EdgeS002G026082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G026082E2U = N3.frac (1959945222105988392929) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1959945222105988392929 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (1959945222105988392929 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082E2U / q11EdgeS002G026082Y) = N3.frac (1959945222105988392929) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082E2AtanArgument = N3.frac (1959945222105988392929) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1959945222105988392929 : Int) * 937373016550000000000 = (1959945222105988392929 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082E2U / q11EdgeS002G026082Y) = q11EdgeS002G026082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082E2LogK : Int := -2
def q11EdgeS002G026082E2LogDown : Rat := ((409670545799 : Rat) / 549755813888)
def q11EdgeS002G026082E2LogUp : Rat := ((819341091599 : Rat) / 1099511627776)
def q11EdgeS002G026082E2LogY : Rat := ((-140085268089 : Rat) / 959426359687)
theorem q11EdgeS002G026082E2LogK_exact : logRed q11EdgeS002G026082E2LogArgument = q11EdgeS002G026082E2LogK := by
  have hBridge1 : q11EdgeS002G026082E2LogArgument = N3.frac (4720053445812138746531037809911672097199041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7068494026156958090808202245523727229618561 : Int) * 4720053445812138746531037809911672097199041 + (-1316836371949644657350720075851883930119637 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082E2LogArgument.num = (4720053445812138746531037809911672097199041 : Int) ∧ q11EdgeS002G026082E2LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (7068494026156958090808202245523727229618561) (-1316836371949644657350720075851883930119637) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4720053445812138746531037809911672097199041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4720053445812138746531037809911672097199041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4720053445812138746531037809911672097199041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3167028787284712335506476254494547003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4720053445812138746531037809911672097199041 : Int) * 8 * (3167028787284712335506476254494547003125000 : Int) = (4720053445812138746531037809911672097199041 : Int) * 25336230298277698684051810035956376025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G026082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4720053445812138746531037809911672097199041) (3167028787284712335506476254494547003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3167028787284712335506476254494547003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3167028787284712335506476254494547003124999 rfl
  have hInt42 : (4 : Int) * 3167028787284712335506476254494547003125000 < (4720053445812138746531037809911672097199041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492045188297566897567208411756828279097122 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G026082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G026082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4720053445812138746531037809911672097199041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G026082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G026082E2LogDown_exact : rdn (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK) = q11EdgeS002G026082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G026082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G026082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G026082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G026082E2LogArgument = N3.frac (4720053445812138746531037809911672097199041) (25336230298277698684051810035956376025000000) := rfl
  have hInt11 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4720053445812138746531037809911672097199041 : Int) * 4 * (6334057574569424671012952508989094006250000 : Int) = (4720053445812138746531037809911672097199041 : Int) * 25336230298277698684051810035956376025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK) = N3.frac (4720053445812138746531037809911672097199041) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6334057574569424671012952508989094006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (819341091598 : Int) * 6334057574569424671012952508989094006250000 ≤ (4720053445812138746531037809911672097199041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2329788715717118570527463815363225688662816 rfl
  have hInt19 : (4720053445812138746531037809911672097199041 : Int) * 1099511627776 < ((819341091598 : Int)+1) * 6334057574569424671012952508989094006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4004268858852306100485488693625868317587183 rfl
  have hBridge20 : (rdn (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK)) = N3.frac (819341091598) 1099511627776 := root129_rdn_cert (819341091598 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G026082E2LogDown = N3.frac (409670545799) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (819341091598 : Int) * 549755813888 = (409670545799 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK)) = q11EdgeS002G026082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G026082E2LogUp_exact : rup (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK) = q11EdgeS002G026082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G026082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G026082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G026082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G026082E2LogArgument = N3.frac (4720053445812138746531037809911672097199041) (25336230298277698684051810035956376025000000) := rfl
  have hInt18 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4720053445812138746531037809911672097199041 : Int) * 4 * (6334057574569424671012952508989094006250000 : Int) = (4720053445812138746531037809911672097199041 : Int) * 25336230298277698684051810035956376025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK) = N3.frac (4720053445812138746531037809911672097199041) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6334057574569424671012952508989094006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((819341091599 : Int)-1) * 6334057574569424671012952508989094006250000 < (4720053445812138746531037809911672097199041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2329788715717118570527463815363225688662815 rfl
  have hInt26 : (4720053445812138746531037809911672097199041 : Int) * 1099511627776 ≤ (819341091599 : Int) * 6334057574569424671012952508989094006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4004268858852306100485488693625868317587184 rfl
  have hBridge27 : (rup (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK)) = N3.frac (819341091599) 1099511627776 := root129_rup_cert (819341091599 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G026082E2LogUp = N3.frac (819341091599) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (819341091599 : Int) * 1099511627776 = (819341091599 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G026082E2LogArgument / pow2z q11EdgeS002G026082E2LogK)) = q11EdgeS002G026082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G026082E2LogY_exact : logCoordinate q11EdgeS002G026082E2LogDown = q11EdgeS002G026082E2LogY := by
  have hBridge1 : q11EdgeS002G026082E2LogDown = N3.frac (409670545799) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409670545799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140085268089 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082E2LogDown - (1 : Rat)) = N3.frac (-140085268089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409670545799 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959426359687 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082E2LogDown + (1 : Rat)) = N3.frac (959426359687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140085268089 : Int) * 549755813888 * (959426359687 : Int) = (-140085268089 : Int) * 549755813888 * (959426359687 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082E2LogDown - (1 : Rat)) / (q11EdgeS002G026082E2LogDown + (1 : Rat))) = N3.frac (-140085268089) (959426359687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082E2LogDown = ((q11EdgeS002G026082E2LogDown - (1 : Rat)) / (q11EdgeS002G026082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082E2LogDown = N3.frac (-140085268089) (959426359687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt23 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140085268089 : Int) * 959426359687 = (-140085268089 : Int) * 959426359687 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082E2LogDown = q11EdgeS002G026082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082E2LogH0 : Rat := ((256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148 : Rat) / 254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865)
def q11EdgeS002G026082E2LogH1 : Rat := ((280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369 : Rat) / 829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755)
def q11EdgeS002G026082E2LogH2 : Rat := ((60986531315218136020676578494004889672788875226052395957154529624770550368 : Rat) / 300282903994596310009460958990775718376273027461563846178831923509305320465)
def q11EdgeS002G026082E2LogH3 : Rat := ((9477742481296879807490734324914416901760437309655 : Rat) / 65243508939787961130304537042763472199745812861997)
def q11EdgeS002G026082E2LogH4 : Rat := ((10302103277304838701524948 : Rat) / 91129395026562621175058931)
def q11EdgeS002G026082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082E2LogP1 : Rat := ((19623882335567001711921 : Rat) / 920498939662248698737969)
def q11EdgeS002G026082E2LogP2 : Rat := ((385096757920178601982284032572391344673510241 : Rat) / 847318297919324170523435546009915223373322244961)
def q11EdgeS002G026082E2LogP3 : Rat := ((7557093465233914728481107792543942648027603178592136206467325282961 : Rat) / 779955594791159246777820672703313554224085785614451548516446554569624209)
def q11EdgeS002G026082E2LogP4 : Rat := ((148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081 : Rat) / 717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521)
def q11EdgeS002G026082E2LogP5 : Rat := ((2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601 : Rat) / 660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849)
def q11EdgeS002G026082E2LogP6 : Rat := ((57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521 : Rat) / 608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681)
theorem q11EdgeS002G026082E2LogH6_exact : hsum (q11EdgeS002G026082E2LogY ^ 2) 6 0 = q11EdgeS002G026082E2LogH6 := by
  have hBridge1 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt2 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge6 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge8 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082E2LogH5_exact : hsum (q11EdgeS002G026082E2LogY ^ 2) 5 1 = q11EdgeS002G026082E2LogH5 := by
  have hBridge1 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt2 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge6 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge8 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19623882335567001711921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920498939662248698737969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH6)) = q11EdgeS002G026082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 5 0 q11EdgeS002G026082E2LogH6 q11EdgeS002G026082E2LogH5 q11EdgeS002G026082E2LogH6_exact hBridge32
theorem q11EdgeS002G026082E2LogH4_exact : hsum (q11EdgeS002G026082E2LogY ^ 2) 4 2 = q11EdgeS002G026082E2LogH4 := by
  have hBridge1 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt2 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge6 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge8 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E2LogH4 = N3.frac (10302103277304838701524948) (91129395026562621175058931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10125488336284735686117659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19623882335567001711921 : Int) * (1 : Int) * (10125488336284735686117659 : Int) = (19623882335567001711921 : Int) * 920498939662248698737969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH5) = N3.frac (19623882335567001711921) (10125488336284735686117659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10125488336284735686117659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91129395026562621175058931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10125488336284735686117659 + (19623882335567001711921 : Int) * 9) * (91129395026562621175058931 : Int) = (10302103277304838701524948 : Int) * 9 * 10125488336284735686117659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH5)) = N3.frac (10302103277304838701524948) (91129395026562621175058931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91129395026562621175058931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91129395026562621175058931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10302103277304838701524948 : Int) * 91129395026562621175058931 = (10302103277304838701524948 : Int) * 91129395026562621175058931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH5)) = q11EdgeS002G026082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 4 1 q11EdgeS002G026082E2LogH5 q11EdgeS002G026082E2LogH4 q11EdgeS002G026082E2LogH5_exact hBridge32
theorem q11EdgeS002G026082E2LogH3_exact : hsum (q11EdgeS002G026082E2LogY ^ 2) 3 3 = q11EdgeS002G026082E2LogH3 := by
  have hBridge1 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt2 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge6 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge8 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E2LogH3 = N3.frac (9477742481296879807490734324914416901760437309655) (65243508939787961130304537042763472199745812861997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E2LogH4 = N3.frac (10302103277304838701524948) (91129395026562621175058931) := rfl
  have hInt19 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91129395026562621175058931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9320501277112565875757791006109067457106544694571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19623882335567001711921 : Int) * (10302103277304838701524948 : Int) * (9320501277112565875757791006109067457106544694571 : Int) = (22463029169187704533277616972192777807698945012 : Int) * 920498939662248698737969 * 91129395026562621175058931 := rfl
  have hBridge23 : ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH4) = N3.frac (22463029169187704533277616972192777807698945012) (9320501277112565875757791006109067457106544694571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9320501277112565875757791006109067457106544694571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65243508939787961130304537042763472199745812861997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9320501277112565875757791006109067457106544694571 + (22463029169187704533277616972192777807698945012 : Int) * 7) * (65243508939787961130304537042763472199745812861997 : Int) = (9477742481296879807490734324914416901760437309655 : Int) * 7 * 9320501277112565875757791006109067457106544694571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH4)) = N3.frac (9477742481296879807490734324914416901760437309655) (65243508939787961130304537042763472199745812861997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65243508939787961130304537042763472199745812861997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65243508939787961130304537042763472199745812861997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9477742481296879807490734324914416901760437309655 : Int) * 65243508939787961130304537042763472199745812861997 = (9477742481296879807490734324914416901760437309655 : Int) * 65243508939787961130304537042763472199745812861997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH4)) = q11EdgeS002G026082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 3 2 q11EdgeS002G026082E2LogH4 q11EdgeS002G026082E2LogH3 q11EdgeS002G026082E2LogH4_exact hBridge32
theorem q11EdgeS002G026082E2LogH2_exact : hsum (q11EdgeS002G026082E2LogY ^ 2) 2 4 = q11EdgeS002G026082E2LogH2 := by
  have hBridge1 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt2 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge6 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge8 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E2LogH2 = N3.frac (60986531315218136020676578494004889672788875226052395957154529624770550368) (300282903994596310009460958990775718376273027461563846178831923509305320465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E2LogH3 = N3.frac (9477742481296879807490734324914416901760437309655) (65243508939787961130304537042763472199745812861997) := rfl
  have hInt19 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65243508939787961130304537042763472199745812861997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60056580798919262001892191798155143675254605492312769235766384701861064093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19623882335567001711921 : Int) * (9477742481296879807490734324914416901760437309655 : Int) * (60056580798919262001892191798155143675254605492312769235766384701861064093 : Int) = (185990103259774803756877339169949199506853946747925344277628984581897255 : Int) * 920498939662248698737969 * 65243508939787961130304537042763472199745812861997 := rfl
  have hBridge23 : ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH3) = N3.frac (185990103259774803756877339169949199506853946747925344277628984581897255) (60056580798919262001892191798155143675254605492312769235766384701861064093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60056580798919262001892191798155143675254605492312769235766384701861064093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300282903994596310009460958990775718376273027461563846178831923509305320465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60056580798919262001892191798155143675254605492312769235766384701861064093 + (185990103259774803756877339169949199506853946747925344277628984581897255 : Int) * 5) * (300282903994596310009460958990775718376273027461563846178831923509305320465 : Int) = (60986531315218136020676578494004889672788875226052395957154529624770550368 : Int) * 5 * 60056580798919262001892191798155143675254605492312769235766384701861064093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH3)) = N3.frac (60986531315218136020676578494004889672788875226052395957154529624770550368) (300282903994596310009460958990775718376273027461563846178831923509305320465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300282903994596310009460958990775718376273027461563846178831923509305320465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300282903994596310009460958990775718376273027461563846178831923509305320465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60986531315218136020676578494004889672788875226052395957154529624770550368 : Int) * 300282903994596310009460958990775718376273027461563846178831923509305320465 = (60986531315218136020676578494004889672788875226052395957154529624770550368 : Int) * 300282903994596310009460958990775718376273027461563846178831923509305320465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH3)) = q11EdgeS002G026082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 2 3 q11EdgeS002G026082E2LogH3 q11EdgeS002G026082E2LogH2 q11EdgeS002G026082E2LogH3_exact hBridge32
theorem q11EdgeS002G026082E2LogH1_exact : hsum (q11EdgeS002G026082E2LogY ^ 2) 1 5 = q11EdgeS002G026082E2LogH1 := by
  have hBridge1 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt2 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge6 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge8 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E2LogH1 = N3.frac (280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369) (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E2LogH2 = N3.frac (60986531315218136020676578494004889672788875226052395957154529624770550368) (300282903994596310009460958990775718376273027461563846178831923509305320465) := rfl
  have hInt19 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300282903994596310009460958990775718376273027461563846178831923509305320465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276410094725726727520703772430289691627166632502852636331732721828231230620706941757657542608235585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19623882335567001711921 : Int) * (60986531315218136020676578494004889672788875226052395957154529624770550368 : Int) * (276410094725726727520703772430289691627166632502852636331732721828231230620706941757657542608235585 : Int) = (1196792514584212963787634662260013712512235243212864770591605965135319339460007361105481356536928 : Int) * 920498939662248698737969 * 300282903994596310009460958990775718376273027461563846178831923509305320465 := rfl
  have hBridge23 : ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH2) = N3.frac (1196792514584212963787634662260013712512235243212864770591605965135319339460007361105481356536928) (276410094725726727520703772430289691627166632502852636331732721828231230620706941757657542608235585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276410094725726727520703772430289691627166632502852636331732721828231230620706941757657542608235585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 276410094725726727520703772430289691627166632502852636331732721828231230620706941757657542608235585 + (1196792514584212963787634662260013712512235243212864770591605965135319339460007361105481356536928 : Int) * 3) * (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 : Int) = (280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369 : Int) * 3 * 276410094725726727520703772430289691627166632502852636331732721828231230620706941757657542608235585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH2)) = N3.frac (280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369) (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369 : Int) * 829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 = (280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369 : Int) * 829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH2)) = q11EdgeS002G026082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 1 4 q11EdgeS002G026082E2LogH2 q11EdgeS002G026082E2LogH1 q11EdgeS002G026082E2LogH2_exact hBridge32
theorem q11EdgeS002G026082E2LogH0_exact : hsum (q11EdgeS002G026082E2LogY ^ 2) 0 6 = q11EdgeS002G026082E2LogH0 := by
  have hBridge1 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt2 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge6 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge8 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E2LogH0 = N3.frac (256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148) (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E2LogH1 = N3.frac (280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369) (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755) := rfl
  have hInt19 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19623882335567001711921 : Int) * (280000472269479366412066676417069732764703338232491230643507539723637188639086963840973986677846369 : Int) * (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) = (1831565440573151415098743623659374684768169282573378520376354769767161145857004852478245029024713724171119584582811288283 : Int) * 920498939662248698737969 * 829230284177180182562111317290869074881499897508557908995198165484693691862120825272972627824706755 := rfl
  have hBridge23 : ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH1) = N3.frac (1831565440573151415098743623659374684768169282573378520376354769767161145857004852478245029024713724171119584582811288283) (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 + (1831565440573151415098743623659374684768169282573378520376354769767161145857004852478245029024713724171119584582811288283 : Int) * 1) * (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) = (256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148 : Int) * 1 * 254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH1)) = N3.frac (256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148) (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148 : Int) * 254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 = (256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148 : Int) * 254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082E2LogY ^ 2) * q11EdgeS002G026082E2LogH1)) = q11EdgeS002G026082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 0 5 q11EdgeS002G026082E2LogH1 q11EdgeS002G026082E2LogH0 q11EdgeS002G026082E2LogH1_exact hBridge32
theorem q11EdgeS002G026082E2LogP0_exact : (q11EdgeS002G026082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082E2LogP0 := by
  have hBridge1 : q11EdgeS002G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082E2LogP1_exact : (q11EdgeS002G026082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082E2LogP1 := by
  have hBridge1 : q11EdgeS002G026082E2LogP1 = N3.frac (19623882335567001711921) (920498939662248698737969) := rfl
  have hBridge2 : q11EdgeS002G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt4 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge8 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge10 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19623882335567001711921 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 1 * 920498939662248698737969 := rfl
  have hBridge15 : (q11EdgeS002G026082E2LogP0 * (q11EdgeS002G026082E2LogY ^ 2)) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19623882335567001711921 : Int) * 920498939662248698737969 = (19623882335567001711921 : Int) * 920498939662248698737969 := rfl
  have hBridge19 : (q11EdgeS002G026082E2LogP0 * (q11EdgeS002G026082E2LogY ^ 2)) = q11EdgeS002G026082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 0 q11EdgeS002G026082E2LogP0 q11EdgeS002G026082E2LogP1 q11EdgeS002G026082E2LogP0_exact hBridge19
theorem q11EdgeS002G026082E2LogP2_exact : (q11EdgeS002G026082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082E2LogP2 := by
  have hBridge1 : q11EdgeS002G026082E2LogP2 = N3.frac (385096757920178601982284032572391344673510241) (847318297919324170523435546009915223373322244961) := rfl
  have hBridge2 : q11EdgeS002G026082E2LogP1 = N3.frac (19623882335567001711921) (920498939662248698737969) := rfl
  have hBridge3 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt4 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge8 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge10 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge9.trans hBridge8
  have hInt11 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847318297919324170523435546009915223373322244961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19623882335567001711921 : Int) * (19623882335567001711921 : Int) * (847318297919324170523435546009915223373322244961 : Int) = (385096757920178601982284032572391344673510241 : Int) * 920498939662248698737969 * 920498939662248698737969 := rfl
  have hBridge15 : (q11EdgeS002G026082E2LogP1 * (q11EdgeS002G026082E2LogY ^ 2)) = N3.frac (385096757920178601982284032572391344673510241) (847318297919324170523435546009915223373322244961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847318297919324170523435546009915223373322244961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847318297919324170523435546009915223373322244961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385096757920178601982284032572391344673510241 : Int) * 847318297919324170523435546009915223373322244961 = (385096757920178601982284032572391344673510241 : Int) * 847318297919324170523435546009915223373322244961 := rfl
  have hBridge19 : (q11EdgeS002G026082E2LogP1 * (q11EdgeS002G026082E2LogY ^ 2)) = q11EdgeS002G026082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 1 q11EdgeS002G026082E2LogP1 q11EdgeS002G026082E2LogP2 q11EdgeS002G026082E2LogP1_exact hBridge19
theorem q11EdgeS002G026082E2LogP3_exact : (q11EdgeS002G026082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082E2LogP3 := by
  have hBridge1 : q11EdgeS002G026082E2LogP3 = N3.frac (7557093465233914728481107792543942648027603178592136206467325282961) (779955594791159246777820672703313554224085785614451548516446554569624209) := rfl
  have hBridge2 : q11EdgeS002G026082E2LogP2 = N3.frac (385096757920178601982284032572391344673510241) (847318297919324170523435546009915223373322244961) := rfl
  have hBridge3 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt4 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge8 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge10 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge9.trans hBridge8
  have hInt11 : (847318297919324170523435546009915223373322244961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779955594791159246777820672703313554224085785614451548516446554569624209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385096757920178601982284032572391344673510241 : Int) * (19623882335567001711921 : Int) * (779955594791159246777820672703313554224085785614451548516446554569624209 : Int) = (7557093465233914728481107792543942648027603178592136206467325282961 : Int) * 847318297919324170523435546009915223373322244961 * 920498939662248698737969 := rfl
  have hBridge15 : (q11EdgeS002G026082E2LogP2 * (q11EdgeS002G026082E2LogY ^ 2)) = N3.frac (7557093465233914728481107792543942648027603178592136206467325282961) (779955594791159246777820672703313554224085785614451548516446554569624209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779955594791159246777820672703313554224085785614451548516446554569624209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779955594791159246777820672703313554224085785614451548516446554569624209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7557093465233914728481107792543942648027603178592136206467325282961 : Int) * 779955594791159246777820672703313554224085785614451548516446554569624209 = (7557093465233914728481107792543942648027603178592136206467325282961 : Int) * 779955594791159246777820672703313554224085785614451548516446554569624209 := rfl
  have hBridge19 : (q11EdgeS002G026082E2LogP2 * (q11EdgeS002G026082E2LogY ^ 2)) = q11EdgeS002G026082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 2 q11EdgeS002G026082E2LogP2 q11EdgeS002G026082E2LogP3 q11EdgeS002G026082E2LogP2_exact hBridge19
theorem q11EdgeS002G026082E2LogP4_exact : (q11EdgeS002G026082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082E2LogP4 := by
  have hBridge1 : q11EdgeS002G026082E2LogP4 = N3.frac (148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081) (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521) := rfl
  have hBridge2 : q11EdgeS002G026082E2LogP3 = N3.frac (7557093465233914728481107792543942648027603178592136206467325282961) (779955594791159246777820672703313554224085785614451548516446554569624209) := rfl
  have hBridge3 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt4 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge8 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge10 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge9.trans hBridge8
  have hInt11 : (779955594791159246777820672703313554224085785614451548516446554569624209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7557093465233914728481107792543942648027603178592136206467325282961 : Int) * (19623882335567001711921 : Int) * (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 : Int) = (148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081 : Int) * 779955594791159246777820672703313554224085785614451548516446554569624209 * 920498939662248698737969 := rfl
  have hBridge15 : (q11EdgeS002G026082E2LogP3 * (q11EdgeS002G026082E2LogY ^ 2)) = N3.frac (148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081) (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081 : Int) * 717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 = (148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081 : Int) * 717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 := rfl
  have hBridge19 : (q11EdgeS002G026082E2LogP3 * (q11EdgeS002G026082E2LogY ^ 2)) = q11EdgeS002G026082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 3 q11EdgeS002G026082E2LogP3 q11EdgeS002G026082E2LogP4 q11EdgeS002G026082E2LogP3_exact hBridge19
theorem q11EdgeS002G026082E2LogP5_exact : (q11EdgeS002G026082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082E2LogP5 := by
  have hBridge1 : q11EdgeS002G026082E2LogP5 = N3.frac (2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601) (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849) := rfl
  have hBridge2 : q11EdgeS002G026082E2LogP4 = N3.frac (148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081) (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521) := rfl
  have hBridge3 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt4 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge8 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge10 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge9.trans hBridge8
  have hInt11 : (717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148299512960632640815071364339091244856360953409814564828332259702692624541123852731878081 : Int) * (19623882335567001711921 : Int) * (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 : Int) = (2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601 : Int) * 717948297988900590962866941377375822408225019487928925536968108644756443170667381188720889891521 * 920498939662248698737969 := rfl
  have hBridge15 : (q11EdgeS002G026082E2LogP4 * (q11EdgeS002G026082E2LogY ^ 2)) = N3.frac (2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601) (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601 : Int) * 660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 = (2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601 : Int) * 660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 := rfl
  have hBridge19 : (q11EdgeS002G026082E2LogP4 * (q11EdgeS002G026082E2LogY ^ 2)) = q11EdgeS002G026082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 4 q11EdgeS002G026082E2LogP4 q11EdgeS002G026082E2LogP5 q11EdgeS002G026082E2LogP4_exact hBridge19
theorem q11EdgeS002G026082E2LogP6_exact : (q11EdgeS002G026082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082E2LogP6 := by
  have hBridge1 : q11EdgeS002G026082E2LogP6 = N3.frac (57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521) (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681) := rfl
  have hBridge2 : q11EdgeS002G026082E2LogP5 = N3.frac (2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601) (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849) := rfl
  have hBridge3 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hInt4 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge8 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge10 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge9.trans hBridge8
  have hInt11 : (660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2910212192761348508241008182839578190247951172577597700690086319231126173402164935280321486673861099536456303601 : Int) * (19623882335567001711921 : Int) * (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 : Int) = (57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521 : Int) * 660870647031099153862081030271209821617708974219739801197870116344218535919116437491473870505795243840739309882013860849 * 920498939662248698737969 := rfl
  have hBridge15 : (q11EdgeS002G026082E2LogP5 * (q11EdgeS002G026082E2LogY ^ 2)) = N3.frac (57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521) (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521 : Int) * 608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 = (57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521 : Int) * 608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 := rfl
  have hBridge19 : (q11EdgeS002G026082E2LogP5 * (q11EdgeS002G026082E2LogY ^ 2)) = q11EdgeS002G026082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2LogY ^ 2) 5 q11EdgeS002G026082E2LogP5 q11EdgeS002G026082E2LogP6 q11EdgeS002G026082E2LogP5_exact hBridge19
def q11EdgeS002G026082E2LogPositive : QI := ⟨((-1847636135661 : Rat) / 1099511627776), ((-1847636135597 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082E2LogPositive_exact : logPos q11EdgeS002G026082E2LogArgument q11EdgeS002G026082E2LogK = q11EdgeS002G026082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082E2LogArgument q11EdgeS002G026082E2LogK q11EdgeS002G026082E2LogDown q11EdgeS002G026082E2LogUp q11EdgeS002G026082E2LogY q11EdgeS002G026082E2LogH0 q11EdgeS002G026082E2LogP6 q11EdgeS002G026082E2LogPositive
    q11EdgeS002G026082E2LogDown_exact q11EdgeS002G026082E2LogUp_exact q11EdgeS002G026082E2LogY_exact q11EdgeS002G026082E2LogH0_exact q11EdgeS002G026082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E2LogDown = N3.frac (409670545799) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082E2LogUp = N3.frac (819341091599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082E2LogY = N3.frac (-140085268089) (959426359687) := rfl
  have hBridge7 : q11EdgeS002G026082E2LogH0 = N3.frac (256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148) (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865) := rfl
  have hBridge8 : q11EdgeS002G026082E2LogP6 = N3.frac (57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521) (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409670545799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409670545798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959426359687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959426359686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140085268089 : Int) * 1 < (0 : Int) * 959426359687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140085268088 rfl
  have hBridge16 : q11EdgeS002G026082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082E2LogY) = N3.frac (140085268089) (959426359687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140085268089) (959426359687))
  have hInt18 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140085268089 : Int) * (256266764547546325651999940278075156007586124357173201981556349562291297474716833286695685173755882602855753889158147715148 : Int) * (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 : Int) = (-35899198413943667816107309352866147438213201148331100789792867261893774211857356290327884054525135361461859400558923513195170386312172 : Int) * 959426359687 * 254435199106973174236901196654415781322817955074599823461179994792524136328859828434217440144731168878684634304575336426865 := rfl
  have hBridge22 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0) = N3.frac (-35899198413943667816107309352866147438213201148331100789792867261893774211857356290327884054525135361461859400558923513195170386312172) (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35899198413943667816107309352866147438213201148331100789792867261893774211857356290327884054525135361461859400558923513195170386312172 : Int) * (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 : Int) = (-71798396827887335632214618705732294876426402296662201579585734523787548423714712580655768109050270722923718801117847026390340772624344 : Int) * 1 * 244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) = N3.frac (-71798396827887335632214618705732294876426402296662201579585734523787548423714712580655768109050270722923718801117847026390340772624344) (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583648537621913361614715000548267228815086112759652337335612999614997045051471503221353973472923707311837618938012737199356378357763361142810115021463071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140085268089 : Int) * (57109661642281137156998374250189199802583048494272179277623119436089780002460201568991696510571661190404460576375198892026578716927521 : Int) * (583648537621913361614715000548267228815086112759652337335612999614997045051471503221353973472923707311837618938012737199356378357763361142810115021463071847 : Int) = (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369 : Int) * 959426359687 * 608330729846030997164308371369633568389533741459403302628047694392695207369938327656689222119629310409275802153399311723486899950523311478875681 := rfl
  have hBridge32 : ((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) = N3.frac (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369) (583648537621913361614715000548267228815086112759652337335612999614997045051471503221353973472923707311837618938012737199356378357763361142810115021463071847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959426359687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140085268089 : Int) * (-140085268089 : Int) * (920498939662248698737969 : Int) = (19623882335567001711921 : Int) * 959426359687 * 959426359687 := rfl
  have hBridge37 : (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) = N3.frac (19623882335567001711921) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082E2LogY ^ 2) = (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogY) := pow_two q11EdgeS002G026082E2LogY
  have hBridge39 : (q11EdgeS002G026082E2LogY ^ 2) = N3.frac (19623882335567001711921) (920498939662248698737969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920498939662248698737969 - (19623882335567001711921 : Int) * 1) * (920498939662248698737969 : Int) = (900875057326681697026048 : Int) * 1 * 920498939662248698737969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2)) = N3.frac (900875057326681697026048) (920498939662248698737969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583648537621913361614715000548267228815086112759652337335612999614997045051471503221353973472923707311837618938012737199356378357763361142810115021463071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920498939662248698737969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (571205883172120403702721470464304828201547465940838049486821196346515461183991016731824057941423527295981816291268799470835594962186537314239341722939162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900875057326681697026048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369 : Int) * 920498939662248698737969 * (571205883172120403702721470464304828201547465940838049486821196346515461183991016731824057941423527295981816291268799470835594962186537314239341722939162624 : Int) = (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369 : Int) * 583648537621913361614715000548267228815086112759652337335612999614997045051471503221353973472923707311837618938012737199356378357763361142810115021463071847 * (900875057326681697026048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))) = N3.frac (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369) (571205883172120403702721470464304828201547465940838049486821196346515461183991016731824057941423527295981816291268799470835594962186537314239341722939162624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571205883172120403702721470464304828201547465940838049486821196346515461183991016731824057941423527295981816291268799470835594962186537314239341722939162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369 : Int) * (285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 : Int) = (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369 : Int) * 1 * 571205883172120403702721470464304828201547465940838049486821196346515461183991016731824057941423527295981816291268799470835594962186537314239341722939162624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2)))) = N3.frac (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369) (285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G026082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G026082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G026082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G026082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819341091599 : Int) * 549755813888 - (409670545799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G026082E2LogUp - q11EdgeS002G026082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819341091598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409670545799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819341091598 : Int) = (1 : Int) * 1099511627776 * (409670545799 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082E2LogUp - q11EdgeS002G026082E2LogDown) / q11EdgeS002G026082E2LogDown) = N3.frac (1) (819341091598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71798396827887335632214618705732294876426402296662201579585734523787548423714712580655768109050270722923718801117847026390340772624344 : Int) * 285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 - (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369 : Int) * 244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255) * (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) = (-32340692432223507969094613765952718267202309354773528892144821815941730882325856907024951142131015083204508101187841415114125980049740995938705286280406743321 : Int) * 244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 * 285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) = N3.frac (-32340692432223507969094613765952718267202309354773528892144821815941730882325856907024951142131015083204508101187841415114125980049740995938705286280406743321) (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32340692432223507969094613765952718267202309354773528892144821815941730882325856907024951142131015083204508101187841415114125980049740995938705286280406743321 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120) * (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 : Int) = (-17621387977278412192721919207797232192106111648993879795435561443215209708847198734852135766848743422549457148265751551839922571083976000556267569142231489627697055921165257 : Int) * 109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) + ((q11EdgeS002G026082E2LogK : Rat) * L2.hi)) = N3.frac (-17621387977278412192721919207797232192106111648993879795435561443215209708847198734852135766848743422549457148265751551839922571083976000556267569142231489627697055921165257) (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71798396827887335632214618705732294876426402296662201579585734523787548423714712580655768109050270722923718801117847026390340772624344 : Int) * 285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 + (8000222261631033116145896539374908413317232223007006015040105044909103333517668416345180235098356980503885734182951196640239044074253421667177369 : Int) * 244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255) * (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) = (-32340692426063336827638718266520377931883629876519260080429427184360849997745847340216346461545226302178773226199849399793253558636756932001530151596680169191 : Int) * 244111836855440305855273289249640236448275076025824817141652778965261048960081693473932611746667239770520824419741555836470412859791255 * 285602941586060201851360735232152414100773732970419024743410598173257730591995508365912028970711763647990908145634399735417797481093268657119670861469581312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) = N3.frac (-32340692426063336827638718266520377931883629876519260080429427184360849997745847340216346461545226302178773226199849399793253558636756932001530151596680169191) (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819341091598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32340692426063336827638718266520377931883629876519260080429427184360849997745847340216346461545226302178773226199849399793253558636756932001530151596680169191 : Int) * 819341091598 + (1 : Int) * 109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120) * (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) = (-32340692425929134926088561006574312512815527067519445853595144785506631900460303285766912134126495141095918668528300281614725794273262743546564228574370219751 : Int) * 109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 * 819341091598 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) + ((q11EdgeS002G026082E2LogUp - q11EdgeS002G026082E2LogDown) / q11EdgeS002G026082E2LogDown)) = N3.frac (-32340692425929134926088561006574312512815527067519445853595144785506631900460303285766912134126495141095918668528300281614725794273262743546564228574370219751) (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32340692425929134926088561006574312512815527067519445853595144785506631900460303285766912134126495141095918668528300281614725794273262743546564228574370219751 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120) * (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 : Int) = (-17621387976678134001801474049372886020744919894330141506803428645514106342861521036540192001155044874847588929370126514502776461975183052769134088901745502876523831799753783 : Int) * 109957132510633177712773883064378679428797887193611324526213080296704226277918270720876131153724029004476499636069243898135852030220908432991073281665788805120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) + ((q11EdgeS002G026082E2LogUp - q11EdgeS002G026082E2LogDown) / q11EdgeS002G026082E2LogDown)) + ((q11EdgeS002G026082E2LogK : Rat) * L2.lo)) = N3.frac (-17621387976678134001801474049372886020744919894330141506803428645514106342861521036540192001155044874847588929370126514502776461975183052769134088901745502876523831799753783) (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1847636135661 : Int) * 10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 ≤ (-17621387977278412192721919207797232192106111648993879795435561443215209708847198734852135766848743422549457148265751551839922571083976000556267569142231489627697055921165257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5959250691954321060669200944884455109742995856212145999670369687198746145569790142437787454238339091640008041677937672288222629511489628366061936729581829916689145232621568 rfl
  have hInt115 : (-17621387977278412192721919207797232192106111648993879795435561443215209708847198734852135766848743422549457148265751551839922571083976000556267569142231489627697055921165257 : Int) * 1099511627776 < ((-1847636135661 : Int)+1) * 10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4527078626152633295788879639105515996671597572744012116309118713899908246474112323466079423672659157840859309479178635746278639850092978234801832960530170083310854767378431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) + ((q11EdgeS002G026082E2LogK : Rat) * L2.hi))) = N3.frac (-1847636135661) 1099511627776 := root129_rdn_cert (-1847636135661 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1847636135597 : Int)-1) * 10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 < (-17621387976678134001801474049372886020744919894330141506803428645514106342861521036540192001155044874847588929370126514502776461975183052769134088901745502876523831799753783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5333354468587356461501182375373655211220135087147033551899673064128676220270272030947810155373758688515930766285905202668477355712295420716323676352567361395886377656123391 rfl
  have hInt119 : (-17621387976678134001801474049372886020744919894330141506803428645514106342861521036540192001155044874847588929370126514502776461975183052769134088901745502876523831799753783 : Int) * 1099511627776 ≤ (-1847636135597 : Int) * 10486329318106954356458080583989971106414593428956158115979488401098654392043902465903866877910998249480867351157116308034501269361582606600863769690112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5152974849519597894956898208616315895194458341809124564079815336969978171773630434956056722537239560964936584871211105366023913649287185884540093337544638604113622343876608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) + ((q11EdgeS002G026082E2LogUp - q11EdgeS002G026082E2LogDown) / q11EdgeS002G026082E2LogDown)) + ((q11EdgeS002G026082E2LogK : Rat) * L2.lo))) = N3.frac (-1847636135597) 1099511627776 := root129_rup_cert (-1847636135597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082E2LogPositive.lo = N3.frac (-1847636135661) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G026082E2LogPositive.hi = N3.frac (-1847636135597) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1847636135661 : Int) * 1099511627776 = (-1847636135661 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) + ((q11EdgeS002G026082E2LogK : Rat) * L2.hi))) = q11EdgeS002G026082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1847636135597 : Int) * 1099511627776 = (-1847636135597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082E2LogY * q11EdgeS002G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E2LogY) * q11EdgeS002G026082E2LogP6) / ((1 : Rat) - (q11EdgeS002G026082E2LogY ^ 2))))) + ((q11EdgeS002G026082E2LogUp - q11EdgeS002G026082E2LogDown) / q11EdgeS002G026082E2LogDown)) + ((q11EdgeS002G026082E2LogK : Rat) * L2.lo))) = q11EdgeS002G026082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082E2LogValue : QI := ⟨((-1847636135661 : Rat) / 1099511627776), ((-1847636135597 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082E2LogValue_exact : logI q11EdgeS002G026082E2LogArgument = q11EdgeS002G026082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082E2LogArgument q11EdgeS002G026082E2LogK q11EdgeS002G026082E2LogPositive q11EdgeS002G026082E2LogValue q11EdgeS002G026082E2LogK_exact q11EdgeS002G026082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E2LogArgument = N3.frac (4720053445812138746531037809911672097199041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (4720053445812138746531037809911672097199041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4720053445812138746531037809911672097199040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082E2LogPositive.lo = N3.frac (-1847636135661) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082E2LogPositive.hi = N3.frac (-1847636135597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082E2LogValue.lo = N3.frac (-1847636135661) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082E2LogValue.hi = N3.frac (-1847636135597) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1847636135661 : Int) * 1099511627776 = (-1847636135661 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082E2LogPositive.lo = q11EdgeS002G026082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1847636135597 : Int) * 1099511627776 = (-1847636135597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082E2LogPositive.hi = q11EdgeS002G026082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082E2AtanMagnitude : Rat := ((1959945222105988392929 : Rat) / 937373016550000000000)
def q11EdgeS002G026082E2AtanReduced : Rat := ((937373016550000000000 : Rat) / 1959945222105988392929)
def q11EdgeS002G026082E2AtanRatio : Rat := ((-85199189005988392929 : Rat) / 4857263460761976785858)
def q11EdgeS002G026082E2AtanDown : Rat := ((-9643032517 : Rat) / 549755813888)
def q11EdgeS002G026082E2AtanUp : Rat := ((-19286065033 : Rat) / 1099511627776)
def q11EdgeS002G026082E2AtanIndex : Nat := 2
theorem q11EdgeS002G026082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082E2AtanArgument = q11EdgeS002G026082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082E2AtanArgument = N3.frac (1959945222105988392929) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (1959945222105988392929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1959945222105988392929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082E2AtanMagnitude = N3.frac (1959945222105988392929) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1959945222105988392929 : Int) * 937373016550000000000 = (1959945222105988392929 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082E2AtanArgument = q11EdgeS002G026082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082E2AtanMagnitude = q11EdgeS002G026082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G026082E2AtanMagnitude = N3.frac (1959945222105988392929) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (1959945222105988392929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022572205555988392928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (1959945222105988392929 : Int) = (937373016550000000000 : Int) * 1 * (1959945222105988392929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082E2AtanMagnitude) = N3.frac (937373016550000000000) (1959945222105988392929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082E2AtanReduced = N3.frac (937373016550000000000) (1959945222105988392929) := rfl
  have hInt14 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 1959945222105988392929 = (937373016550000000000 : Int) * 1959945222105988392929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082E2AtanMagnitude) = q11EdgeS002G026082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082E2AtanIndex_exact : atIdx q11EdgeS002G026082E2AtanReduced = q11EdgeS002G026082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G026082E2AtanReduced = N3.frac (937373016550000000000) (1959945222105988392929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1959945222105988392929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959945222105988392928 rfl
  have hInt12 : (1 : Int) * 1959945222105988392929 ≤ (937373016550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5539038910294011607071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G026082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1959945222105988392929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959945222105988392928 rfl
  have hInt24 : (3 : Int) * 1959945222105988392929 ≤ (937373016550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1619148466082034821213 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G026082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1959945222105988392929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959945222105988392928 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (937373016550000000000 : Int) * 8 < (5 : Int) * 1959945222105988392929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2300741978129941964644 rfl
  have hBridge37 : q11EdgeS002G026082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G026082E2AtanIndex]
theorem q11EdgeS002G026082E2AtanRatio_exact : (q11EdgeS002G026082E2AtanReduced - (q11EdgeS002G026082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082E2AtanReduced * ((q11EdgeS002G026082E2AtanIndex : Rat) / 4)) = q11EdgeS002G026082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G026082E2AtanReduced = N3.frac (937373016550000000000) (1959945222105988392929) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G026082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G026082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G026082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3919890444211976785858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 2 - (1 : Int) * 1959945222105988392929) * (3919890444211976785858 : Int) = (-85199189005988392929 : Int) * 1959945222105988392929 * 2 := rfl
  have hBridge16 : (q11EdgeS002G026082E2AtanReduced - ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-85199189005988392929) (3919890444211976785858) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (1 : Int) * (1959945222105988392929 : Int) = (468686508275000000000 : Int) * 1959945222105988392929 * 2 := rfl
  have hBridge22 : (q11EdgeS002G026082E2AtanReduced * ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (468686508275000000000) (1959945222105988392929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1959945222105988392929 + (468686508275000000000 : Int) * 1) * (1959945222105988392929 : Int) = (2428631730380988392929 : Int) * 1 * 1959945222105988392929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082E2AtanReduced * ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2428631730380988392929) (1959945222105988392929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3919890444211976785858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1959945222105988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4857263460761976785858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2428631730380988392929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-85199189005988392929 : Int) * 1959945222105988392929 * (4857263460761976785858 : Int) = (-85199189005988392929 : Int) * 3919890444211976785858 * (2428631730380988392929 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082E2AtanReduced - ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082E2AtanReduced * ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-85199189005988392929) (4857263460761976785858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082E2AtanRatio = N3.frac (-85199189005988392929) (4857263460761976785858) := rfl
  have hInt35 : (4857263460761976785858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4857263460761976785858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-85199189005988392929 : Int) * 4857263460761976785858 = (-85199189005988392929 : Int) * 4857263460761976785858 := rfl
  have hBridge38 : ((q11EdgeS002G026082E2AtanReduced - ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082E2AtanReduced * ((q11EdgeS002G026082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082E2AtanDown_exact : rdn q11EdgeS002G026082E2AtanRatio = q11EdgeS002G026082E2AtanDown := by
  have hBridge1 : q11EdgeS002G026082E2AtanRatio = N3.frac (-85199189005988392929) (4857263460761976785858) := rfl
  have hInt2 : 0 < (4857263460761976785858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-19286065034 : Int) * 4857263460761976785858 ≤ (-85199189005988392929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2358010165328601093268 rfl
  have hInt4 : (-85199189005988392929 : Int) * 1099511627776 < ((-19286065034 : Int)+1) * 4857263460761976785858 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2499253295433375692589 rfl
  have hBridge5 : (rdn q11EdgeS002G026082E2AtanRatio) = N3.frac (-19286065034) 1099511627776 := root129_rdn_cert (-19286065034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19286065034 : Int) * 549755813888 = (-9643032517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082E2AtanRatio) = q11EdgeS002G026082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082E2AtanUp_exact : rup q11EdgeS002G026082E2AtanRatio = q11EdgeS002G026082E2AtanUp := by
  have hBridge1 : q11EdgeS002G026082E2AtanRatio = N3.frac (-85199189005988392929) (4857263460761976785858) := rfl
  have hInt2 : 0 < (4857263460761976785858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-19286065033 : Int)-1) * 4857263460761976785858 < (-85199189005988392929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358010165328601093267 rfl
  have hInt4 : (-85199189005988392929 : Int) * 1099511627776 ≤ (-19286065033 : Int) * 4857263460761976785858 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2499253295433375692590 rfl
  have hBridge5 : (rup q11EdgeS002G026082E2AtanRatio) = N3.frac (-19286065033) 1099511627776 := root129_rup_cert (-19286065033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082E2AtanUp = N3.frac (-19286065033) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19286065033 : Int) * 1099511627776 = (-19286065033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082E2AtanRatio) = q11EdgeS002G026082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082E2AtanH0 : Rat := ((8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G026082E2AtanH1 : Rat := ((9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G026082E2AtanH2 : Rat := ((19127437404080428023626917022289029095043935128300481214792443535822973037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G026082E2AtanH3 : Rat := ((9040877923774003721559075613772291730418469467855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G026082E2AtanH4 : Rat := ((3323709111255114956244383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G026082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082E2AtanP1 : Rat := ((92988076123919355289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G026082E2AtanP2 : Rat := ((8646782301227820870325074543241412273521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G026082E2AtanP3 : Rat := ((804047650853531188496661531693659840086845496816574046002569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G026082E2AtanP4 : Rat := ((74766844164826689539702443702966680064469003290670077184577140037612578117737441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G026082E2AtanP5 : Rat := ((6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G026082E2AtanP6 : Rat := ((646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G026082E2AtanH6_exact : hsum (-q11EdgeS002G026082E2AtanDown ^ 2) 6 0 = q11EdgeS002G026082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge8 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (-92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082E2AtanH5_exact : hsum (-q11EdgeS002G026082E2AtanDown ^ 2) 5 1 = q11EdgeS002G026082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge8 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (-92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-92988076123919355289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH6)) = q11EdgeS002G026082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E2AtanDown ^ 2) 5 0 q11EdgeS002G026082E2AtanH6 q11EdgeS002G026082E2AtanH5 q11EdgeS002G026082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0de215b2996d8043 : q11EdgeS002G026082E2AtanH4 = N3.frac (3323709111255114956244383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanH4_exact : hsum (-q11EdgeS002G026082E2AtanDown ^ 2) 4 2 = q11EdgeS002G026082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge8 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (-92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E2AtanH4 = N3.frac (3323709111255114956244383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0de215b2996d8043
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92988076123919355289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-92988076123919355289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH5) = N3.frac (-92988076123919355289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-92988076123919355289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323709111255114956244383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH5)) = N3.frac (3323709111255114956244383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323709111255114956244383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323709111255114956244383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH5)) = q11EdgeS002G026082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E2AtanDown ^ 2) 4 1 q11EdgeS002G026082E2AtanH5 q11EdgeS002G026082E2AtanH4 q11EdgeS002G026082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_64fa4766e822e1e1 : q11EdgeS002G026082E2AtanH3 = N3.frac (9040877923774003721559075613772291730418469467855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanH3_exact : hsum (-q11EdgeS002G026082E2AtanDown ^ 2) 3 3 = q11EdgeS002G026082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge8 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (-92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E2AtanH3 = N3.frac (9040877923774003721559075613772291730418469467855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_64fa4766e822e1e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E2AtanH4 = N3.frac (3323709111255114956244383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0de215b2996d8043
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-92988076123919355289 : Int) * (3323709111255114956244383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-309065315851154975174898379958493386087591687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH4) = N3.frac (-309065315851154975174898379958493386087591687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-309065315851154975174898379958493386087591687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040877923774003721559075613772291730418469467855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH4)) = N3.frac (9040877923774003721559075613772291730418469467855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040877923774003721559075613772291730418469467855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040877923774003721559075613772291730418469467855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH4)) = q11EdgeS002G026082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E2AtanDown ^ 2) 3 2 q11EdgeS002G026082E2AtanH4 q11EdgeS002G026082E2AtanH3 q11EdgeS002G026082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a977bbd844d5ddf9 : q11EdgeS002G026082E2AtanH2 = N3.frac (19127437404080428023626917022289029095043935128300481214792443535822973037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanH2_exact : hsum (-q11EdgeS002G026082E2AtanDown ^ 2) 2 4 = q11EdgeS002G026082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge8 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (-92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E2AtanH2 = N3.frac (19127437404080428023626917022289029095043935128300481214792443535822973037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a977bbd844d5ddf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E2AtanH3 = N3.frac (9040877923774003721559075613772291730418469467855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_64fa4766e822e1e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-92988076123919355289 : Int) * (9040877923774003721559075613772291730418469467855 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-840693844602959028445245588577091830107788511166063223614722509735095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH3) = N3.frac (-840693844602959028445245588577091830107788511166063223614722509735095) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-840693844602959028445245588577091830107788511166063223614722509735095 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127437404080428023626917022289029095043935128300481214792443535822973037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH3)) = N3.frac (19127437404080428023626917022289029095043935128300481214792443535822973037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127437404080428023626917022289029095043935128300481214792443535822973037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127437404080428023626917022289029095043935128300481214792443535822973037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH3)) = q11EdgeS002G026082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E2AtanDown ^ 2) 2 3 q11EdgeS002G026082E2AtanH3 q11EdgeS002G026082E2AtanH2 q11EdgeS002G026082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f510ab004fc5a4d2 : q11EdgeS002G026082E2AtanH1 = N3.frac (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanH1_exact : hsum (-q11EdgeS002G026082E2AtanDown ^ 2) 1 5 = q11EdgeS002G026082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge8 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (-92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E2AtanH1 = N3.frac (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f510ab004fc5a4d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E2AtanH2 = N3.frac (19127437404080428023626917022289029095043935128300481214792443535822973037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a977bbd844d5ddf9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-92988076123919355289 : Int) * (19127437404080428023626917022289029095043935128300481214792443535822973037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1778623605386133262617899974305321948324912791525082444266227194140350472218625206780270342693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH2) = N3.frac (-1778623605386133262617899974305321948324912791525082444266227194140350472218625206780270342693) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1778623605386133262617899974305321948324912791525082444266227194140350472218625206780270342693 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH2)) = N3.frac (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH2)) = q11EdgeS002G026082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E2AtanDown ^ 2) 1 4 q11EdgeS002G026082E2AtanH2 q11EdgeS002G026082E2AtanH1 q11EdgeS002G026082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d989ff66883d162a : q11EdgeS002G026082E2AtanH0 = N3.frac (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanH0_exact : hsum (-q11EdgeS002G026082E2AtanDown ^ 2) 0 6 = q11EdgeS002G026082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge8 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (-92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E2AtanH0 = N3.frac (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d989ff66883d162a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E2AtanH1 = N3.frac (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f510ab004fc5a4d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-92988076123919355289 : Int) * (9635194136115907402543046438407853632606845881434779406965237901847515052952155731342130707828187 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-895958165797887387788471951386555726303210332730061266573301269788143306986510208858431466652104375695850158421731043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH1) = N3.frac (-895958165797887387788471951386555726303210332730061266573301269788143306986510208858431466652104375695850158421731043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-895958165797887387788471951386555726303210332730061266573301269788143306986510208858431466652104375695850158421731043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH1)) = N3.frac (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082E2AtanDown ^ 2)) * q11EdgeS002G026082E2AtanH1)) = q11EdgeS002G026082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E2AtanDown ^ 2) 0 5 q11EdgeS002G026082E2AtanH1 q11EdgeS002G026082E2AtanH0 q11EdgeS002G026082E2AtanH1_exact hBridge33
theorem q11EdgeS002G026082E2AtanP0_exact : (q11EdgeS002G026082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0bd449f5eaf1a71d : q11EdgeS002G026082E2AtanP1 = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanP1_exact : (q11EdgeS002G026082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G026082E2AtanP1 = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0bd449f5eaf1a71d
  have hBridge2 : q11EdgeS002G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge10 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (92988076123919355289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E2AtanP0 * (q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92988076123919355289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (92988076123919355289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E2AtanP0 * (q11EdgeS002G026082E2AtanDown ^ 2)) = q11EdgeS002G026082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2AtanDown ^ 2) 0 q11EdgeS002G026082E2AtanP0 q11EdgeS002G026082E2AtanP1 q11EdgeS002G026082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_033609c96b0174d6 : q11EdgeS002G026082E2AtanP2 = N3.frac (8646782301227820870325074543241412273521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanP2_exact : (q11EdgeS002G026082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G026082E2AtanP2 = N3.frac (8646782301227820870325074543241412273521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_033609c96b0174d6
  have hBridge2 : q11EdgeS002G026082E2AtanP1 = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0bd449f5eaf1a71d
  have hBridge3 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge10 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92988076123919355289 : Int) * (92988076123919355289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8646782301227820870325074543241412273521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E2AtanP1 * (q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (8646782301227820870325074543241412273521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8646782301227820870325074543241412273521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8646782301227820870325074543241412273521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E2AtanP1 * (q11EdgeS002G026082E2AtanDown ^ 2)) = q11EdgeS002G026082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2AtanDown ^ 2) 1 q11EdgeS002G026082E2AtanP1 q11EdgeS002G026082E2AtanP2 q11EdgeS002G026082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c30f71ac54f62063 : q11EdgeS002G026082E2AtanP3 = N3.frac (804047650853531188496661531693659840086845496816574046002569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanP3_exact : (q11EdgeS002G026082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G026082E2AtanP3 = N3.frac (804047650853531188496661531693659840086845496816574046002569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c30f71ac54f62063
  have hBridge2 : q11EdgeS002G026082E2AtanP2 = N3.frac (8646782301227820870325074543241412273521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_033609c96b0174d6
  have hBridge3 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge10 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8646782301227820870325074543241412273521 : Int) * (92988076123919355289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (804047650853531188496661531693659840086845496816574046002569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E2AtanP2 * (q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (804047650853531188496661531693659840086845496816574046002569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (804047650853531188496661531693659840086845496816574046002569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (804047650853531188496661531693659840086845496816574046002569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E2AtanP2 * (q11EdgeS002G026082E2AtanDown ^ 2)) = q11EdgeS002G026082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2AtanDown ^ 2) 2 q11EdgeS002G026082E2AtanP2 q11EdgeS002G026082E2AtanP3 q11EdgeS002G026082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09985878162035d5 : q11EdgeS002G026082E2AtanP4 = N3.frac (74766844164826689539702443702966680064469003290670077184577140037612578117737441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanP4_exact : (q11EdgeS002G026082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G026082E2AtanP4 = N3.frac (74766844164826689539702443702966680064469003290670077184577140037612578117737441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_09985878162035d5
  have hBridge2 : q11EdgeS002G026082E2AtanP3 = N3.frac (804047650853531188496661531693659840086845496816574046002569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c30f71ac54f62063
  have hBridge3 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge10 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (804047650853531188496661531693659840086845496816574046002569 : Int) * (92988076123919355289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (74766844164826689539702443702966680064469003290670077184577140037612578117737441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E2AtanP3 * (q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (74766844164826689539702443702966680064469003290670077184577140037612578117737441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74766844164826689539702443702966680064469003290670077184577140037612578117737441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (74766844164826689539702443702966680064469003290670077184577140037612578117737441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E2AtanP3 * (q11EdgeS002G026082E2AtanDown ^ 2)) = q11EdgeS002G026082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2AtanDown ^ 2) 3 q11EdgeS002G026082E2AtanP3 q11EdgeS002G026082E2AtanP4 q11EdgeS002G026082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9b3db071d9d98153 : q11EdgeS002G026082E2AtanP5 = N3.frac (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanP5_exact : (q11EdgeS002G026082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G026082E2AtanP5 = N3.frac (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b3db071d9d98153
  have hBridge2 : q11EdgeS002G026082E2AtanP4 = N3.frac (74766844164826689539702443702966680064469003290670077184577140037612578117737441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_09985878162035d5
  have hBridge3 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge10 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74766844164826689539702443702966680064469003290670077184577140037612578117737441 : Int) * (92988076123919355289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E2AtanP4 * (q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E2AtanP4 * (q11EdgeS002G026082E2AtanDown ^ 2)) = q11EdgeS002G026082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2AtanDown ^ 2) 4 q11EdgeS002G026082E2AtanP4 q11EdgeS002G026082E2AtanP5 q11EdgeS002G026082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_abec923b7de50fa5 : q11EdgeS002G026082E2AtanP6 = N3.frac (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanP6_exact : (q11EdgeS002G026082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G026082E2AtanP6 = N3.frac (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_abec923b7de50fa5
  have hBridge2 : q11EdgeS002G026082E2AtanP5 = N3.frac (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b3db071d9d98153
  have hBridge3 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9643032517 : Int) * (-9643032517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92988076123919355289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E2AtanDown ^ 2) = (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanDown) := pow_two q11EdgeS002G026082E2AtanDown
  have hBridge10 : (q11EdgeS002G026082E2AtanDown ^ 2) = N3.frac (92988076123919355289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6952424996744119859644710870617274063871977387874807072069580559196828720116526002860688824096675449 : Int) * (92988076123919355289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E2AtanP5 * (q11EdgeS002G026082E2AtanDown ^ 2)) = N3.frac (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E2AtanP5 * (q11EdgeS002G026082E2AtanDown ^ 2)) = q11EdgeS002G026082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E2AtanDown ^ 2) 5 q11EdgeS002G026082E2AtanP5 q11EdgeS002G026082E2AtanP6 q11EdgeS002G026082E2AtanP5_exact hBridge19
def q11EdgeS002G026082E2AtanSeries : QI := ⟨((-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413 : Rat) / (45045 * 2 ^ 507)), ((-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G026082E2AtanShifted : QI := ⟨((802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G026082E2AtanPositive : QI := ⟨((404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103 : Rat) / (859165191650390625 * 2 ^ 507)), ((2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G026082E2AtanValue : QI := ⟨((309151744091 : Rat) / 274877906944), ((618303488183 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7d24fb2aa2681095 : q11EdgeS002G026082E2AtanSeries.lo = N3.frac (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83ac424adb7b73b4 : q11EdgeS002G026082E2AtanSeries.hi = N3.frac (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanSeries_exact : atser q11EdgeS002G026082E2AtanRatio = q11EdgeS002G026082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082E2AtanRatio q11EdgeS002G026082E2AtanDown q11EdgeS002G026082E2AtanUp q11EdgeS002G026082E2AtanH0 q11EdgeS002G026082E2AtanP6 q11EdgeS002G026082E2AtanSeries
    q11EdgeS002G026082E2AtanDown_exact q11EdgeS002G026082E2AtanUp_exact q11EdgeS002G026082E2AtanH0_exact q11EdgeS002G026082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E2AtanDown = N3.frac (-9643032517) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082E2AtanUp = N3.frac (-19286065033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082E2AtanH0 = N3.frac (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d989ff66883d162a
  have hBridge7 : q11EdgeS002G026082E2AtanP6 = N3.frac (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_abec923b7de50fa5
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9643032517 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9643032516 rfl
  have hBridge11 : q11EdgeS002G026082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-9643032517 : Int) * (8736892935946641822727211460656461241688179770285687391817640244055743116740234914978369253216626788129581972972017785117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-84250142678881065273510649735845321919749313499406473898994424607637346835325012327355145060400938962986828574986182632985549649489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanH0) = N3.frac (-84250142678881065273510649735845321919749313499406473898994424607637346835325012327355145060400938962986828574986182632985549649489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G026082E2AtanDown) = N3.frac (9643032517) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9643032517) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9643032517 : Int) * (646492624843081993353410964543898987249858783075620483441976012542837389829497363460184877016353016763453673448354599761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6234149403362521684404119803961152008013756648856257591782234771684580805569248161612330403900338081401029870285582925641843428437 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G026082E2AtanDown) * q11EdgeS002G026082E2AtanP6) = N3.frac (6234149403362521684404119803961152008013756648856257591782234771684580805569248161612330403900338081401029870285582925641843428437) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6234149403362521684404119803961152008013756648856257591782234771684580805569248161612330403900338081401029870285582925641843428437 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6234149403362521684404119803961152008013756648856257591782234771684580805569248161612330403900338081401029870285582925641843428437 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G026082E2AtanDown) * q11EdgeS002G026082E2AtanP6) / (13 : Rat)) = N3.frac (6234149403362521684404119803961152008013756648856257591782234771684580805569248161612330403900338081401029870285582925641843428437) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-84250142678881065273510649735845321919749313499406473898994424607637346835325012327355145060400938962986828574986182632985549649489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6234149403362521684404119803961152008013756648856257591782234771684580805569248161612330403900338081401029870285582925641843428437 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanH0) - (((-q11EdgeS002G026082E2AtanDown) * q11EdgeS002G026082E2AtanP6) / (13 : Rat))) = N3.frac (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-84250142678881065273510649735845321919749313499406473898994424607637346835325012327355145060400938962986828574986182632985549649489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6234149403362521684404119803961152008013756648856257591782234771684580805569248161612330403900338081401029870285582925641843428437 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-331019561569826159884629489429509614207887112011261631802511556675964544298266643646551357685062889303585023605051539629072258247220942425364406591951984003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanH0) + (((-q11EdgeS002G026082E2AtanDown) * q11EdgeS002G026082E2AtanP6) / (13 : Rat))) = N3.frac (-331019561569826159884629489429509614207887112011261631802511556675964544298266643646551357685062889303585023605051539629072258247220942425364406591951984003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-19286065033 : Int) * 549755813888 - (-9643032517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G026082E2AtanUp - q11EdgeS002G026082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-331019561569826159884629489429509614207887112011261631802511556675964544298266643646551357685062889303585023605051539629072258247220942425364406591951984003 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanH0) + (((-q11EdgeS002G026082E2AtanDown) * q11EdgeS002G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G026082E2AtanUp - q11EdgeS002G026082E2AtanDown)) = N3.frac (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G026082E2AtanSeries.lo = N3.frac (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d24fb2aa2681095
  have hBridge53 : q11EdgeS002G026082E2AtanSeries.hi = N3.frac (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83ac424adb7b73b4
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanH0) - (((-q11EdgeS002G026082E2AtanDown) * q11EdgeS002G026082E2AtanP6) / (13 : Rat))) = q11EdgeS002G026082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G026082E2AtanDown * q11EdgeS002G026082E2AtanH0) + (((-q11EdgeS002G026082E2AtanDown) * q11EdgeS002G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G026082E2AtanUp - q11EdgeS002G026082E2AtanDown)) = q11EdgeS002G026082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2cd22fe3797f04fa : q11EdgeS002G026082E2AtanShifted.lo = N3.frac (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f7ea3433b91cd00 : q11EdgeS002G026082E2AtanShifted.hi = N3.frac (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanShifted_exact : atanS q11EdgeS002G026082E2AtanReduced = q11EdgeS002G026082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082E2AtanReduced q11EdgeS002G026082E2AtanRatio q11EdgeS002G026082E2AtanIndex q11EdgeS002G026082E2AtanSeries q11EdgeS002G026082E2AtanShifted
    q11EdgeS002G026082E2AtanIndex_exact q11EdgeS002G026082E2AtanRatio_exact q11EdgeS002G026082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G026082E2AtanSeries.lo = N3.frac (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d24fb2aa2681095
  have hBridge9 : q11EdgeS002G026082E2AtanSeries.hi = N3.frac (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83ac424adb7b73b4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-331019561569826159884672692084874916483160032561503082585927092009541118163377694533519131830045484193344997054750568971976367384222021515039104566911052413 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G026082E2AtanSeries.lo) = N3.frac (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-331019561552660734658923450603510585006711187176978721238993047704962258501596127292164597143275878999325380558067359439574728788196839146009726317095802243 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G026082E2AtanSeries.hi) = N3.frac (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G026082E2AtanShifted.lo = N3.frac (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cd22fe3797f04fa
  have hBridge21 : q11EdgeS002G026082E2AtanShifted.hi = N3.frac (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f7ea3433b91cd00
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G026082E2AtanSeries.lo) = q11EdgeS002G026082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G026082E2AtanSeries.hi) = q11EdgeS002G026082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G026082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ad9ce03f09147e18 : q11EdgeS002G026082E2AtanPositive.lo = N3.frac (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41396f7c63b7ea71 : q11EdgeS002G026082E2AtanPositive.hi = N3.frac (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E2AtanPositive_exact : atanP q11EdgeS002G026082E2AtanMagnitude = q11EdgeS002G026082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082E2AtanMagnitude q11EdgeS002G026082E2AtanReduced q11EdgeS002G026082E2AtanShifted q11EdgeS002G026082E2AtanPositive
    q11EdgeS002G026082E2AtanReduced_exact q11EdgeS002G026082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E2AtanMagnitude = N3.frac (1959945222105988392929) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (1959945222105988392929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022572205555988392928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082E2AtanShifted.lo = N3.frac (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cd22fe3797f04fa
  have hBridge24 : q11EdgeS002G026082E2AtanShifted.hi = N3.frac (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f7ea3433b91cd00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (160592514535189589348278627024923736255297269882070548854552188961478632699478497159131634146783265129223978812930564749555650892087236588358192825633108801997869879585993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082E2AtanShifted.hi) = N3.frac (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (802962572674310924222794309086949729247744885366649182543823922565040475575640247590714656950964224743983722736660173268887269448009758617368940093768680612977481923256339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082E2AtanShifted.lo) = N3.frac (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082E2AtanPositive.lo = N3.frac (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad9ce03f09147e18
  have hBridge46 : q11EdgeS002G026082E2AtanPositive.hi = N3.frac (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41396f7c63b7ea71
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082E2AtanShifted.hi) = q11EdgeS002G026082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082E2AtanShifted.lo) = q11EdgeS002G026082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082E2AtanValue_exact : atanI q11EdgeS002G026082E2AtanArgument = q11EdgeS002G026082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082E2AtanArgument q11EdgeS002G026082E2AtanMagnitude q11EdgeS002G026082E2AtanPositive q11EdgeS002G026082E2AtanValue
    q11EdgeS002G026082E2AtanMagnitude_exact q11EdgeS002G026082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E2AtanArgument = N3.frac (1959945222105988392929) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (1959945222105988392929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1959945222105988392929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082E2AtanPositive.lo = N3.frac (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad9ce03f09147e18
  have hBridge10 : q11EdgeS002G026082E2AtanPositive.hi = N3.frac (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41396f7c63b7ea71
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1236606976364 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88315445968823670022041951199909873549717977800533186216070048638317729576600617545241747518288430397957392182062000492160434160762658298864821452926393553964986875772928 rfl
  have hInt13 : (404870692946756136481139552366321343259581460926814376875129996748302059541358945531508159498233515912931217134282645563194085813472629022166801607438545107755179918562103 : Int) * 1099511627776 < ((1236606976364 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 271669612460575037338173209673135057630942766740506495039483807992273937559748418892055374817698758954732282345589228508352728244289606178887091450548806446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS002G026082E2AtanPositive.lo) = N3.frac (1236606976364) 1099511627776 := root129_rdn_cert (1236606976364 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1236606976366 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 441577241722881203927841756935420467031047965590764551720668574090923667698406401443196487229788386111004364608580710815369923168121843932165989841684016577758799956279295 rfl
  have hInt17 : (2024353464735417704933296214330010636010654147699601569384103524597388977659935812278249102952528406377724685057805558028678655942980850160268861131715895547731564890071021 : Int) * 1099511627776 ≤ (1236606976366 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1358348050424112332873234047429804188872255757114433854557100709062034667983338780743289124450147560652444008029675434187195888857139478456593574675691983422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS002G026082E2AtanPositive.hi) = N3.frac (1236606976366) 1099511627776 := root129_rup_cert (1236606976366 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082E2AtanValue.lo = N3.frac (309151744091) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G026082E2AtanValue.hi = N3.frac (618303488183) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1236606976364 : Int) * 274877906944 = (309151744091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082E2AtanPositive.lo) = q11EdgeS002G026082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1236606976366 : Int) * 549755813888 = (618303488183 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082E2AtanPositive.hi) = q11EdgeS002G026082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082E2 : EV := ⟨⟨((-69694232983 : Rat) / 137438953472), ((-278776931925 : Rat) / 549755813888)⟩, ⟨((-1847636135661 : Rat) / 2199023255552), ((-1847636135597 : Rat) / 2199023255552)⟩, ⟨((309151744091 : Rat) / 274877906944), ((618303488183 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G026082E2AtU_exact : edge q11EdgeS002G026082E2U q11EdgeS002G026082Y = q11EdgeS002G026082E2 := by
  refine q11Edge082_exact q11EdgeS002G026082E2U q11EdgeS002G026082Y q11EdgeS002G026082E2LogArgument q11EdgeS002G026082E2AtanArgument q11EdgeS002G026082E2LogValue q11EdgeS002G026082E2AtanValue q11EdgeS002G026082E2
    q11EdgeS002G026082E2LogArgument_exact q11EdgeS002G026082E2AtanArgument_exact q11EdgeS002G026082E2LogValue_exact q11EdgeS002G026082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E2U = N3.frac (1959945222105988392929) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (1959945222105988392929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1959945222105988392929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082E2LogValue.lo = N3.frac (-1847636135661) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082E2LogValue.hi = N3.frac (-1847636135597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1847636135661 : Int) * (2199023255552 : Int) = (-1847636135661 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.lo) = N3.frac (-1847636135661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1847636135597 : Int) * (2199023255552 : Int) = (-1847636135597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.hi) = N3.frac (-1847636135597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082E2AtanValue.lo = N3.frac (309151744091) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G026082E2AtanValue.hi = N3.frac (618303488183) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1847636135661 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4046659391213 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4046659391213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1959945222105988392929 : Int) * (-4046659391213 : Int) * (11068807158730405397910215720960000 : Int) = (-7931230739298247059891711373932877 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7931230739298247059891711373932877) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (309151744091 : Int) * (2161876398189532304279339008 : Int) = (452797660828553605790703125 : Int) * 1006702146581156321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.lo) = N3.frac (452797660828553605790703125) (2161876398189532304279339008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7931230739298247059891711373932877 : Int) * 2161876398189532304279339008 + (452797660828553605790703125 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (-5612906715856052598243311373932877 : Int) * 11068807158730405397910215720960000 * 2161876398189532304279339008 := rfl
  have hBridge57 : ((q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.lo)) = N3.frac (-5612906715856052598243311373932877) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1847636135597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4046659391149 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4046659391149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1959945222105988392929 : Int) * (-4046659391149 : Int) * (11068807158730405397910215720960000 : Int) = (-7931230739172810565676928116785421 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.hi) - (1 : Rat))) = N3.frac (-7931230739172810565676928116785421) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (618303488183 : Int) * (4323752796379064608558678016 : Int) = (905595321658571856919765625 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.hi) = N3.frac (905595321658571856919765625) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7931230739172810565676928116785421 : Int) * 4323752796379064608558678016 + (905595321658571856919765625 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (-5612906715726866611962328116785421 : Int) * 11068807158730405397910215720960000 * 4323752796379064608558678016 := rfl
  have hBridge77 : ((q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.hi)) = N3.frac (-5612906715726866611962328116785421) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-557553863864 : Int) * 11068807158730405397910215720960000 ≤ (-5612906715856052598243311373932877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9910388707585719321651846156648448 rfl
  have hInt80 : (-5612906715856052598243311373932877 : Int) * 1099511627776 < ((-557553863864 : Int)+1) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158418451144686076258369564311551 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.lo))) = N3.frac (-557553863864) 1099511627776 := root129_rdn_cert (-557553863864 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-557553863850 : Int)-1) * 11068807158730405397910215720960000 < (-5612906715726866611962328116785421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8057389705742354728820774801506303 rfl
  have hInt84 : (-5612906715726866611962328116785421 : Int) * 1099511627776 ≤ (-557553863850 : Int) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3011417452988050669089440919453696 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.hi))) = N3.frac (-557553863850) 1099511627776 := root129_rup_cert (-557553863850 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082E2.g.lo = N3.frac (-69694232983) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-557553863864 : Int) * 137438953472 = (-69694232983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.lo))) = q11EdgeS002G026082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082E2.g.hi = N3.frac (-278776931925) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-557553863850 : Int) * 549755813888 = (-278776931925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E2AtanValue.hi))) = q11EdgeS002G026082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082E2.l.lo = N3.frac (-1847636135661) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1847636135661 : Int) * 2199023255552 = (-1847636135661 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.lo) = q11EdgeS002G026082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082E2.l.hi = N3.frac (-1847636135597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1847636135597 : Int) * 2199023255552 = (-1847636135597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E2LogValue.hi) = q11EdgeS002G026082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082E2.a.lo = N3.frac (309151744091) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (309151744091 : Int) * 274877906944 = (309151744091 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G026082E2AtanValue.lo = q11EdgeS002G026082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082E2.a.hi = N3.frac (618303488183) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (618303488183 : Int) * 549755813888 = (618303488183 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G026082E2AtanValue.hi = q11EdgeS002G026082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082E2_exact : edge (q11EdgeS002G026082X - 2) q11EdgeS002G026082Y = q11EdgeS002G026082E2 := by
  rw [q11EdgeS002G026082E2U_exact]
  exact q11EdgeS002G026082E2AtU_exact

end Li2Lean.P0.Q11Data
end
