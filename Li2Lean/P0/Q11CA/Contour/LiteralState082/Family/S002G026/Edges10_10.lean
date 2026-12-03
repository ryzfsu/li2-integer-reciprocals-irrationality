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
def q11EdgeS002G026082F01U : Rat := ((19577232787276224010429 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082F01LogArgument : Rat := ((384146711779359237450033297175183480300764041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082F01AtanArgument : Rat := ((19577232787276224010429 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082F01U_exact : q11EdgeS002G026082X + frequencyEdge 1 = q11EdgeS002G026082F01U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 2 + (3 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (19577232787276224010429 : Int) * 5033510732905781605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G026082X + frequencyEdge 1) = N3.frac (19577232787276224010429) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082F01U = N3.frac (19577232787276224010429) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19577232787276224010429 : Int) * 5033510732905781605000 = (19577232787276224010429 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X + frequencyEdge 1) = q11EdgeS002G026082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082F01LogArgument_exact : q11EdgeS002G026082F01U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082F01LogArgument := by
  have hBridge1 : q11EdgeS002G026082F01U = N3.frac (19577232787276224010429) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19577232787276224010429 : Int) * (19577232787276224010429 : Int) * (25336230298277698684051810035956376025000000 : Int) = (383268043607203190876130797175183480300764041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082F01U * q11EdgeS002G026082F01U) = N3.frac (383268043607203190876130797175183480300764041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01U ^ 2) = (q11EdgeS002G026082F01U * q11EdgeS002G026082F01U) := pow_two q11EdgeS002G026082F01U
  have hBridge8 : (q11EdgeS002G026082F01U ^ 2) = N3.frac (383268043607203190876130797175183480300764041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((383268043607203190876130797175183480300764041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (384146711779359237450033297175183480300764041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082F01U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (384146711779359237450033297175183480300764041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082F01LogArgument = N3.frac (384146711779359237450033297175183480300764041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384146711779359237450033297175183480300764041 : Int) * 25336230298277698684051810035956376025000000 = (384146711779359237450033297175183480300764041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082F01U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082F01AtanArgument_exact : q11EdgeS002G026082F01U / q11EdgeS002G026082Y = q11EdgeS002G026082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G026082F01U = N3.frac (19577232787276224010429) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19577232787276224010429 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (19577232787276224010429 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082F01U / q11EdgeS002G026082Y) = N3.frac (19577232787276224010429) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082F01AtanArgument = N3.frac (19577232787276224010429) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19577232787276224010429 : Int) * 937373016550000000000 = (19577232787276224010429 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082F01U / q11EdgeS002G026082Y) = q11EdgeS002G026082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082F01LogK : Int := 4
def q11EdgeS002G026082F01LogDown : Rat := ((520960709477 : Rat) / 549755813888)
def q11EdgeS002G026082F01LogUp : Rat := ((1041921418955 : Rat) / 1099511627776)
def q11EdgeS002G026082F01LogY : Rat := ((-28795104411 : Rat) / 1070716523365)
theorem q11EdgeS002G026082F01LogK_exact : logRed q11EdgeS002G026082F01LogArgument = q11EdgeS002G026082F01LogK := by
  have hBridge1 : q11EdgeS002G026082F01LogArgument = N3.frac (384146711779359237450033297175183480300764041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3933610175252176494375938388815859215746439 : Int) * 384146711779359237450033297175183480300764041 + (59641209306013955666827993396465263824514473 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082F01LogArgument.num = (384146711779359237450033297175183480300764041 : Int) ∧ q11EdgeS002G026082F01LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (-3933610175252176494375938388815859215746439) (59641209306013955666827993396465263824514473) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384146711779359237450033297175183480300764041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384146711779359237450033297175183480300764041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384146711779359237450033297175183480300764041 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (384146711779359237450033297175183480300764041 : Int) * 1 * (405379684772443178944828960575302016400000000 : Int) = (384146711779359237450033297175183480300764041 : Int) * 25336230298277698684051810035956376025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082F01LogArgument / pow2z (4 : Int)) = N3.frac (384146711779359237450033297175183480300764041) (405379684772443178944828960575302016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (405379684772443178944828960575302016400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405379684772443178944828960575302016399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384146711779359237450033297175183480300764041 : Int) * 3 ≤ (4 : Int) * 405379684772443178944828960575302016400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469078603751695003429215950775657624697707877 rfl
  have hBridge42 : (q11EdgeS002G026082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (405379684772443178944828960575302016400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405379684772443178944828960575302016399999999 rfl
  have hInt45 : (2 : Int) * 405379684772443178944828960575302016400000000 ≤ (384146711779359237450033297175183480300764041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341680765793191354460441970374946408102292123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G026082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384146711779359237450033297175183480300764041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G026082F01LogDown_exact : rdn (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK) = q11EdgeS002G026082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogArgument = N3.frac (384146711779359237450033297175183480300764041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405379684772443178944828960575302016400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384146711779359237450033297175183480300764041 : Int) * 1 * (405379684772443178944828960575302016400000000 : Int) = (384146711779359237450033297175183480300764041 : Int) * 25336230298277698684051810035956376025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK) = N3.frac (384146711779359237450033297175183480300764041) (405379684772443178944828960575302016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405379684772443178944828960575302016400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041921418954 : Int) * 405379684772443178944828960575302016400000000 ≤ (384146711779359237450033297175183480300764041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91964923413482959034729962372521930797602816 rfl
  have hInt18 : (384146711779359237450033297175183480300764041 : Int) * 1099511627776 < ((1041921418954 : Int)+1) * 405379684772443178944828960575302016400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313414761358960219910098998202780085602397183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK)) = N3.frac (1041921418954) 1099511627776 := root129_rdn_cert (1041921418954 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F01LogDown = N3.frac (520960709477) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041921418954 : Int) * 549755813888 = (520960709477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK)) = q11EdgeS002G026082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F01LogUp_exact : rup (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK) = q11EdgeS002G026082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogArgument = N3.frac (384146711779359237450033297175183480300764041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405379684772443178944828960575302016400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384146711779359237450033297175183480300764041 : Int) * 1 * (405379684772443178944828960575302016400000000 : Int) = (384146711779359237450033297175183480300764041 : Int) * 25336230298277698684051810035956376025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK) = N3.frac (384146711779359237450033297175183480300764041) (405379684772443178944828960575302016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405379684772443178944828960575302016400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041921418955 : Int)-1) * 405379684772443178944828960575302016400000000 < (384146711779359237450033297175183480300764041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91964923413482959034729962372521930797602815 rfl
  have hInt18 : (384146711779359237450033297175183480300764041 : Int) * 1099511627776 ≤ (1041921418955 : Int) * 405379684772443178944828960575302016400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313414761358960219910098998202780085602397184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK)) = N3.frac (1041921418955) 1099511627776 := root129_rup_cert (1041921418955 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082F01LogUp = N3.frac (1041921418955) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041921418955 : Int) * 1099511627776 = (1041921418955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082F01LogArgument / pow2z q11EdgeS002G026082F01LogK)) = q11EdgeS002G026082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082F01LogY_exact : logCoordinate q11EdgeS002G026082F01LogDown = q11EdgeS002G026082F01LogY := by
  have hBridge1 : q11EdgeS002G026082F01LogDown = N3.frac (520960709477) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((520960709477 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-28795104411 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082F01LogDown - (1 : Rat)) = N3.frac (-28795104411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((520960709477 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1070716523365 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082F01LogDown + (1 : Rat)) = N3.frac (1070716523365) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28795104411 : Int) * 549755813888 * (1070716523365 : Int) = (-28795104411 : Int) * 549755813888 * (1070716523365 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082F01LogDown - (1 : Rat)) / (q11EdgeS002G026082F01LogDown + (1 : Rat))) = N3.frac (-28795104411) (1070716523365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082F01LogDown = ((q11EdgeS002G026082F01LogDown - (1 : Rat)) / (q11EdgeS002G026082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082F01LogDown = N3.frac (-28795104411) (1070716523365) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt23 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28795104411 : Int) * 1070716523365 = (-28795104411 : Int) * 1070716523365 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082F01LogDown = q11EdgeS002G026082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082F01LogH0 : Rat := ((152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132 : Rat) / 152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125)
def q11EdgeS002G026082F01LogH1 : Rat := ((133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101 : Rat) / 399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375)
def q11EdgeS002G026082F01LogH2 : Rat := ((23216255648475933721283252770938530526708226987370084331724473958072541152 : Rat) / 116021307088870570785138489035260469893868946842262049366843766944810203125)
def q11EdgeS002G026082F01LogH3 : Rat := ((14465554395596749368105331534996485004569271980487 : Rat) / 101201918209283696028454054581537868522654018848125)
def q11EdgeS002G026082F01LogH4 : Rat := ((12618235029817522025067764 : Rat) / 113496953467276426501399275)
def q11EdgeS002G026082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F01LogP1 : Rat := ((829158038040391656921 : Rat) / 1146433873406832590923225)
def q11EdgeS002G026082F01LogP2 : Rat := ((687503052046991578010002447944823767200241 : Rat) / 1314310626094593454914987721838154136657844400625)
def q11EdgeS002G026082F01LogP3 : Rat := ((570048681782064808035720064702283633851278063829716907180517961 : Rat) / 1506770221933384036170629727730655453167129179769637004764204765517015625)
def q11EdgeS002G026082F01LogP4 : Rat := ((472660446573928410602553747382945080730286665741240842344809449045909200895790458081 : Rat) / 1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625)
def q11EdgeS002G026082F01LogP5 : Rat := ((391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601 : Rat) / 1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625)
def q11EdgeS002G026082F01LogP6 : Rat := ((324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521 : Rat) / 2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625)
theorem q11EdgeS002G026082F01LogH6_exact : hsum (q11EdgeS002G026082F01LogY ^ 2) 6 0 = q11EdgeS002G026082F01LogH6 := by
  have hBridge1 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt2 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge6 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge8 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082F01LogH5_exact : hsum (q11EdgeS002G026082F01LogY ^ 2) 5 1 = q11EdgeS002G026082F01LogH5 := by
  have hBridge1 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt2 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge6 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge8 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829158038040391656921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1146433873406832590923225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH6)) = q11EdgeS002G026082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 5 0 q11EdgeS002G026082F01LogH6 q11EdgeS002G026082F01LogH5 q11EdgeS002G026082F01LogH6_exact hBridge32
theorem q11EdgeS002G026082F01LogH4_exact : hsum (q11EdgeS002G026082F01LogY ^ 2) 4 2 = q11EdgeS002G026082F01LogH4 := by
  have hBridge1 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt2 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge6 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge8 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogH4 = N3.frac (12618235029817522025067764) (113496953467276426501399275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12610772607475158500155475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829158038040391656921 : Int) * (1 : Int) * (12610772607475158500155475 : Int) = (829158038040391656921 : Int) * 1146433873406832590923225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH5) = N3.frac (829158038040391656921) (12610772607475158500155475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12610772607475158500155475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113496953467276426501399275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12610772607475158500155475 + (829158038040391656921 : Int) * 9) * (113496953467276426501399275 : Int) = (12618235029817522025067764 : Int) * 9 * 12610772607475158500155475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH5)) = N3.frac (12618235029817522025067764) (113496953467276426501399275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113496953467276426501399275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113496953467276426501399275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12618235029817522025067764 : Int) * 113496953467276426501399275 = (12618235029817522025067764 : Int) * 113496953467276426501399275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH5)) = q11EdgeS002G026082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 4 1 q11EdgeS002G026082F01LogH5 q11EdgeS002G026082F01LogH4 q11EdgeS002G026082F01LogH5_exact hBridge32
theorem q11EdgeS002G026082F01LogH3_exact : hsum (q11EdgeS002G026082F01LogY ^ 2) 3 3 = q11EdgeS002G026082F01LogH3 := by
  have hBridge1 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt2 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge6 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge8 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogH3 = N3.frac (14465554395596749368105331534996485004569271980487) (101201918209283696028454054581537868522654018848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F01LogH4 = N3.frac (12618235029817522025067764) (113496953467276426501399275) := rfl
  have hInt19 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113496953467276426501399275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14457416887040528004064864940219695503236288406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829158038040391656921 : Int) * (12618235029817522025067764 : Int) * (14457416887040528004064864940219695503236288406875 : Int) = (1162501222317337720066656396684214476140510516 : Int) * 1146433873406832590923225 * 113496953467276426501399275 := rfl
  have hBridge23 : ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH4) = N3.frac (1162501222317337720066656396684214476140510516) (14457416887040528004064864940219695503236288406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14457416887040528004064864940219695503236288406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101201918209283696028454054581537868522654018848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14457416887040528004064864940219695503236288406875 + (1162501222317337720066656396684214476140510516 : Int) * 7) * (101201918209283696028454054581537868522654018848125 : Int) = (14465554395596749368105331534996485004569271980487 : Int) * 7 * 14457416887040528004064864940219695503236288406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH4)) = N3.frac (14465554395596749368105331534996485004569271980487) (101201918209283696028454054581537868522654018848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101201918209283696028454054581537868522654018848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101201918209283696028454054581537868522654018848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14465554395596749368105331534996485004569271980487 : Int) * 101201918209283696028454054581537868522654018848125 = (14465554395596749368105331534996485004569271980487 : Int) * 101201918209283696028454054581537868522654018848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH4)) = q11EdgeS002G026082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 3 2 q11EdgeS002G026082F01LogH4 q11EdgeS002G026082F01LogH3 q11EdgeS002G026082F01LogH4_exact hBridge32
theorem q11EdgeS002G026082F01LogH2_exact : hsum (q11EdgeS002G026082F01LogY ^ 2) 2 4 = q11EdgeS002G026082F01LogH2 := by
  have hBridge1 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt2 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge6 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge8 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogH2 = N3.frac (23216255648475933721283252770938530526708226987370084331724473958072541152) (116021307088870570785138489035260469893868946842262049366843766944810203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F01LogH3 = N3.frac (14465554395596749368105331534996485004569271980487) (101201918209283696028454054581537868522654018848125) := rfl
  have hInt19 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101201918209283696028454054581537868522654018848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829158038040391656921 : Int) * (14465554395596749368105331534996485004569271980487 : Int) * (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) = (11994230701819564255554963886436547934437618917674458355720569110500527 : Int) * 1146433873406832590923225 * 101201918209283696028454054581537868522654018848125 := rfl
  have hBridge23 : ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH3) = N3.frac (11994230701819564255554963886436547934437618917674458355720569110500527) (116021307088870570785138489035260469893868946842262049366843766944810203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116021307088870570785138489035260469893868946842262049366843766944810203125 + (11994230701819564255554963886436547934437618917674458355720569110500527 : Int) * 5) * (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) = (23216255648475933721283252770938530526708226987370084331724473958072541152 : Int) * 5 * 116021307088870570785138489035260469893868946842262049366843766944810203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH3)) = N3.frac (23216255648475933721283252770938530526708226987370084331724473958072541152) (116021307088870570785138489035260469893868946842262049366843766944810203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23216255648475933721283252770938530526708226987370084331724473958072541152 : Int) * 116021307088870570785138489035260469893868946842262049366843766944810203125 = (23216255648475933721283252770938530526708226987370084331724473958072541152 : Int) * 116021307088870570785138489035260469893868946842262049366843766944810203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH3)) = q11EdgeS002G026082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 2 3 q11EdgeS002G026082F01LogH3 q11EdgeS002G026082F01LogH2 q11EdgeS002G026082F01LogH3_exact hBridge32
theorem q11EdgeS002G026082F01LogH1_exact : hsum (q11EdgeS002G026082F01LogY ^ 2) 1 5 = q11EdgeS002G026082F01LogH1 := by
  have hBridge1 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt2 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge6 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge8 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogH1 = N3.frac (133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101) (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F01LogH2 = N3.frac (23216255648475933721283252770938530526708226987370084331724473958072541152) (116021307088870570785138489035260469893868946842262049366843766944810203125) := rfl
  have hInt19 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116021307088870570785138489035260469893868946842262049366843766944810203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133010756483617492626191314550480451780239175513923677418724846975516428776728311858392243530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829158038040391656921 : Int) * (23216255648475933721283252770938530526708226987370084331724473958072541152 : Int) * (133010756483617492626191314550480451780239175513923677418724846975516428776728311858392243530078125 : Int) = (19249944984134465927700729001204663371915171811521114036329251830043374991680244796642238112992 : Int) * 1146433873406832590923225 * 116021307088870570785138489035260469893868946842262049366843766944810203125 := rfl
  have hBridge23 : ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH2) = N3.frac (19249944984134465927700729001204663371915171811521114036329251830043374991680244796642238112992) (133010756483617492626191314550480451780239175513923677418724846975516428776728311858392243530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133010756483617492626191314550480451780239175513923677418724846975516428776728311858392243530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133010756483617492626191314550480451780239175513923677418724846975516428776728311858392243530078125 + (19249944984134465927700729001204663371915171811521114036329251830043374991680244796642238112992 : Int) * 3) * (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 : Int) = (133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101 : Int) * 3 * 133010756483617492626191314550480451780239175513923677418724846975516428776728311858392243530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH2)) = N3.frac (133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101) (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101 : Int) * 399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 = (133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101 : Int) * 399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH2)) = q11EdgeS002G026082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 1 4 q11EdgeS002G026082F01LogH2 q11EdgeS002G026082F01LogH1 q11EdgeS002G026082F01LogH2_exact hBridge32
theorem q11EdgeS002G026082F01LogH0_exact : hsum (q11EdgeS002G026082F01LogY ^ 2) 0 6 = q11EdgeS002G026082F01LogH0 := by
  have hBridge1 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt2 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge6 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge8 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082F01LogH0 = N3.frac (152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132) (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082F01LogH1 = N3.frac (133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101) (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375) := rfl
  have hInt19 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829158038040391656921 : Int) * (133068506318569896023974416737484065770354921029358240760833834731006558901703352592782170244417101 : Int) * (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) = (36778273874690291802437408105268555220717327129882664950335498626397791470137139314003952540562005720068716086405802007 : Int) * 1146433873406832590923225 * 399032269450852477878573943651441355340717526541771032256174540926549286330184935575176730590234375 := rfl
  have hBridge23 : ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH1) = N3.frac (36778273874690291802437408105268555220717327129882664950335498626397791470137139314003952540562005720068716086405802007) (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 + (36778273874690291802437408105268555220717327129882664950335498626397791470137139314003952540562005720068716086405802007 : Int) * 1) * (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) = (152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132 : Int) * 1 * 152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH1)) = N3.frac (152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132) (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132 : Int) * 152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 = (152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132 : Int) * 152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082F01LogY ^ 2) * q11EdgeS002G026082F01LogH1)) = q11EdgeS002G026082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 0 5 q11EdgeS002G026082F01LogH1 q11EdgeS002G026082F01LogH0 q11EdgeS002G026082F01LogH1_exact hBridge32
theorem q11EdgeS002G026082F01LogP0_exact : (q11EdgeS002G026082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F01LogP0 := by
  have hBridge1 : q11EdgeS002G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082F01LogP1_exact : (q11EdgeS002G026082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F01LogP1 := by
  have hBridge1 : q11EdgeS002G026082F01LogP1 = N3.frac (829158038040391656921) (1146433873406832590923225) := rfl
  have hBridge2 : q11EdgeS002G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt4 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge8 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge10 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (829158038040391656921 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1 * 1146433873406832590923225 := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogP0 * (q11EdgeS002G026082F01LogY ^ 2)) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (829158038040391656921 : Int) * 1146433873406832590923225 = (829158038040391656921 : Int) * 1146433873406832590923225 := rfl
  have hBridge19 : (q11EdgeS002G026082F01LogP0 * (q11EdgeS002G026082F01LogY ^ 2)) = q11EdgeS002G026082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 0 q11EdgeS002G026082F01LogP0 q11EdgeS002G026082F01LogP1 q11EdgeS002G026082F01LogP0_exact hBridge19
theorem q11EdgeS002G026082F01LogP2_exact : (q11EdgeS002G026082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F01LogP2 := by
  have hBridge1 : q11EdgeS002G026082F01LogP2 = N3.frac (687503052046991578010002447944823767200241) (1314310626094593454914987721838154136657844400625) := rfl
  have hBridge2 : q11EdgeS002G026082F01LogP1 = N3.frac (829158038040391656921) (1146433873406832590923225) := rfl
  have hBridge3 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt4 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge8 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge10 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge9.trans hBridge8
  have hInt11 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1314310626094593454914987721838154136657844400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (829158038040391656921 : Int) * (829158038040391656921 : Int) * (1314310626094593454914987721838154136657844400625 : Int) = (687503052046991578010002447944823767200241 : Int) * 1146433873406832590923225 * 1146433873406832590923225 := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogP1 * (q11EdgeS002G026082F01LogY ^ 2)) = N3.frac (687503052046991578010002447944823767200241) (1314310626094593454914987721838154136657844400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1314310626094593454914987721838154136657844400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1314310626094593454914987721838154136657844400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (687503052046991578010002447944823767200241 : Int) * 1314310626094593454914987721838154136657844400625 = (687503052046991578010002447944823767200241 : Int) * 1314310626094593454914987721838154136657844400625 := rfl
  have hBridge19 : (q11EdgeS002G026082F01LogP1 * (q11EdgeS002G026082F01LogY ^ 2)) = q11EdgeS002G026082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 1 q11EdgeS002G026082F01LogP1 q11EdgeS002G026082F01LogP2 q11EdgeS002G026082F01LogP1_exact hBridge19
theorem q11EdgeS002G026082F01LogP3_exact : (q11EdgeS002G026082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F01LogP3 := by
  have hBridge1 : q11EdgeS002G026082F01LogP3 = N3.frac (570048681782064808035720064702283633851278063829716907180517961) (1506770221933384036170629727730655453167129179769637004764204765517015625) := rfl
  have hBridge2 : q11EdgeS002G026082F01LogP2 = N3.frac (687503052046991578010002447944823767200241) (1314310626094593454914987721838154136657844400625) := rfl
  have hBridge3 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt4 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge8 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge10 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge9.trans hBridge8
  have hInt11 : (1314310626094593454914987721838154136657844400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1506770221933384036170629727730655453167129179769637004764204765517015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (687503052046991578010002447944823767200241 : Int) * (829158038040391656921 : Int) * (1506770221933384036170629727730655453167129179769637004764204765517015625 : Int) = (570048681782064808035720064702283633851278063829716907180517961 : Int) * 1314310626094593454914987721838154136657844400625 * 1146433873406832590923225 := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogP2 * (q11EdgeS002G026082F01LogY ^ 2)) = N3.frac (570048681782064808035720064702283633851278063829716907180517961) (1506770221933384036170629727730655453167129179769637004764204765517015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1506770221933384036170629727730655453167129179769637004764204765517015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1506770221933384036170629727730655453167129179769637004764204765517015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570048681782064808035720064702283633851278063829716907180517961 : Int) * 1506770221933384036170629727730655453167129179769637004764204765517015625 = (570048681782064808035720064702283633851278063829716907180517961 : Int) * 1506770221933384036170629727730655453167129179769637004764204765517015625 := rfl
  have hBridge19 : (q11EdgeS002G026082F01LogP2 * (q11EdgeS002G026082F01LogY ^ 2)) = q11EdgeS002G026082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 2 q11EdgeS002G026082F01LogP2 q11EdgeS002G026082F01LogP3 q11EdgeS002G026082F01LogP2_exact hBridge19
theorem q11EdgeS002G026082F01LogP4_exact : (q11EdgeS002G026082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F01LogP4 := by
  have hBridge1 : q11EdgeS002G026082F01LogP4 = N3.frac (472660446573928410602553747382945080730286665741240842344809449045909200895790458081) (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625) := rfl
  have hBridge2 : q11EdgeS002G026082F01LogP3 = N3.frac (570048681782064808035720064702283633851278063829716907180517961) (1506770221933384036170629727730655453167129179769637004764204765517015625) := rfl
  have hBridge3 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt4 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge8 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge10 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge9.trans hBridge8
  have hInt11 : (1506770221933384036170629727730655453167129179769637004764204765517015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570048681782064808035720064702283633851278063829716907180517961 : Int) * (829158038040391656921 : Int) * (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 : Int) = (472660446573928410602553747382945080730286665741240842344809449045909200895790458081 : Int) * 1506770221933384036170629727730655453167129179769637004764204765517015625 * 1146433873406832590923225 := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogP3 * (q11EdgeS002G026082F01LogY ^ 2)) = N3.frac (472660446573928410602553747382945080730286665741240842344809449045909200895790458081) (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472660446573928410602553747382945080730286665741240842344809449045909200895790458081 : Int) * 1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 = (472660446573928410602553747382945080730286665741240842344809449045909200895790458081 : Int) * 1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 := rfl
  have hBridge19 : (q11EdgeS002G026082F01LogP3 * (q11EdgeS002G026082F01LogY ^ 2)) = q11EdgeS002G026082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 3 q11EdgeS002G026082F01LogP3 q11EdgeS002G026082F01LogP4 q11EdgeS002G026082F01LogP3_exact hBridge19
theorem q11EdgeS002G026082F01LogP5_exact : (q11EdgeS002G026082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F01LogP5 := by
  have hBridge1 : q11EdgeS002G026082F01LogP5 = N3.frac (391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601) (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625) := rfl
  have hBridge2 : q11EdgeS002G026082F01LogP4 = N3.frac (472660446573928410602553747382945080730286665741240842344809449045909200895790458081) (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625) := rfl
  have hBridge3 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt4 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge8 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge10 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge9.trans hBridge8
  have hInt11 : (1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472660446573928410602553747382945080730286665741240842344809449045909200895790458081 : Int) * (829158038040391656921 : Int) * (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 : Int) = (391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601 : Int) * 1727412421865162241898588500655590282860249032648359446996426584097615958139328725433665500390625 * 1146433873406832590923225 := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogP4 * (q11EdgeS002G026082F01LogY ^ 2)) = N3.frac (391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601) (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601 : Int) * 1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 = (391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601 : Int) * 1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 := rfl
  have hBridge19 : (q11EdgeS002G026082F01LogP4 * (q11EdgeS002G026082F01LogY ^ 2)) = q11EdgeS002G026082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 4 q11EdgeS002G026082F01LogP4 q11EdgeS002G026082F01LogP5 q11EdgeS002G026082F01LogP4_exact hBridge19
theorem q11EdgeS002G026082F01LogP6_exact : (q11EdgeS002G026082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F01LogP6 := by
  have hBridge1 : q11EdgeS002G026082F01LogP6 = N3.frac (324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521) (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625) := rfl
  have hBridge2 : q11EdgeS002G026082F01LogP5 = N3.frac (391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601) (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625) := rfl
  have hBridge3 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hInt4 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge8 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge10 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge9.trans hBridge8
  have hInt11 : (1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391910208540533841485812629193863547650830918251011459660690726519591637391882853902663239133913184028601 : Int) * (829158038040391656921 : Int) * (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 : Int) = (324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521 : Int) * 1980364113769955503933528606858125094923395677516187228807231592206495671362838350497746923382066002896684812066884765625 * 1146433873406832590923225 := rfl
  have hBridge15 : (q11EdgeS002G026082F01LogP5 * (q11EdgeS002G026082F01LogY ^ 2)) = N3.frac (324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521) (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521 : Int) * 2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 = (324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521 : Int) * 2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 := rfl
  have hBridge19 : (q11EdgeS002G026082F01LogP5 * (q11EdgeS002G026082F01LogY ^ 2)) = q11EdgeS002G026082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01LogY ^ 2) 5 q11EdgeS002G026082F01LogP5 q11EdgeS002G026082F01LogP6 q11EdgeS002G026082F01LogP5_exact hBridge19
def q11EdgeS002G026082F01LogPositive : QI := ⟨((93416883617 : Rat) / 34359738368), ((1494670137873 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082F01LogPositive_exact : logPos q11EdgeS002G026082F01LogArgument q11EdgeS002G026082F01LogK = q11EdgeS002G026082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082F01LogArgument q11EdgeS002G026082F01LogK q11EdgeS002G026082F01LogDown q11EdgeS002G026082F01LogUp q11EdgeS002G026082F01LogY q11EdgeS002G026082F01LogH0 q11EdgeS002G026082F01LogP6 q11EdgeS002G026082F01LogPositive
    q11EdgeS002G026082F01LogDown_exact q11EdgeS002G026082F01LogUp_exact q11EdgeS002G026082F01LogY_exact q11EdgeS002G026082F01LogH0_exact q11EdgeS002G026082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F01LogDown = N3.frac (520960709477) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082F01LogUp = N3.frac (1041921418955) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082F01LogY = N3.frac (-28795104411) (1070716523365) := rfl
  have hBridge7 : q11EdgeS002G026082F01LogH0 = N3.frac (152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132) (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125) := rfl
  have hBridge8 : q11EdgeS002G026082F01LogP6 = N3.frac (324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521) (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (520960709477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520960709476 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1070716523365 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070716523364 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28795104411 : Int) * 1 < (0 : Int) * 1070716523365 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28795104410 rfl
  have hBridge16 : q11EdgeS002G026082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082F01LogY) = N3.frac (28795104411) (1070716523365) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28795104411) (1070716523365))
  have hInt18 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28795104411 : Int) * (152524815034161264094684140136180900864322184495876299283107168098526564486408690127640517052959644228764799245236532755132 : Int) * (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 : Int) = (-4391967974177136131418175205287084799172197447302363436797355353899600759643262822643153605613998972136695963828039955075647436087252 : Int) * 1070716523365 * 152488036760286573802881702728075632309101467168746416618156832599900166694938552988326513100419082223044730529150126953125 := rfl
  have hBridge22 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0) = N3.frac (-4391967974177136131418175205287084799172197447302363436797355353899600759643262822643153605613998972136695963828039955075647436087252) (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4391967974177136131418175205287084799172197447302363436797355353899600759643262822643153605613998972136695963828039955075647436087252 : Int) * (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 : Int) = (-8783935948354272262836350410574169598344394894604726873594710707799201519286525645286307211227997944273391927656079910151294872174504 : Int) * 1 * 163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) = N3.frac (-8783935948354272262836350410574169598344394894604726873594710707799201519286525645286307211227997944273391927656079910151294872174504) (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2430908220304893362953074807086476350472469494906592067411527116076223414237527444587494927195615153113203654226729025892106462082008904266163033243408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28795104411 : Int) * (324955499601469786166186211505490561417169998461947351358348720765633221516526606070326461800059014414783343550319988243597521 : Int) * (2430908220304893362953074807086476350472469494906592067411527116076223414237527444587494927195615153113203654226729025892106462082008904266163033243408203125 : Int) = (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131 : Int) * 1070716523365 * 2270356501705179382788589256101954515177735887864615000753978876256700041980982793953237805225018792584815462806929506931291833676211406494140625 := rfl
  have hBridge32 : ((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) = N3.frac (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131) (2430908220304893362953074807086476350472469494906592067411527116076223414237527444587494927195615153113203654226729025892106462082008904266163033243408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1070716523365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28795104411 : Int) * (-28795104411 : Int) * (1146433873406832590923225 : Int) = (829158038040391656921 : Int) * 1070716523365 * 1070716523365 := rfl
  have hBridge37 : (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) = N3.frac (829158038040391656921) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082F01LogY ^ 2) = (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogY) := pow_two q11EdgeS002G026082F01LogY
  have hBridge39 : (q11EdgeS002G026082F01LogY ^ 2) = N3.frac (829158038040391656921) (1146433873406832590923225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1146433873406832590923225 - (829158038040391656921 : Int) * 1) * (1146433873406832590923225 : Int) = (1145604715368792199266304 : Int) * 1 * 1146433873406832590923225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2)) = N3.frac (1145604715368792199266304) (1146433873406832590923225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2430908220304893362953074807086476350472469494906592067411527116076223414237527444587494927195615153113203654226729025892106462082008904266163033243408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1146433873406832590923225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2429150066487774779541498938420937373541640584103572671272191891760011663588339394203205033607896833400861507225973312783097668551759459736197529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1145604715368792199266304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131 : Int) * 1146433873406832590923225 * (2429150066487774779541498938420937373541640584103572671272191891760011663588339394203205033607896833400861507225973312783097668551759459736197529600000000000 : Int) = (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131 : Int) * 2430908220304893362953074807086476350472469494906592067411527116076223414237527444587494927195615153113203654226729025892106462082008904266163033243408203125 * (1145604715368792199266304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))) = N3.frac (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131) (2429150066487774779541498938420937373541640584103572671272191891760011663588339394203205033607896833400861507225973312783097668551759459736197529600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2429150066487774779541498938420937373541640584103572671272191891760011663588339394203205033607896833400861507225973312783097668551759459736197529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131 : Int) * (1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 : Int) = (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131 : Int) * 1 * 2429150066487774779541498938420937373541640584103572671272191891760011663588339394203205033607896833400861507225973312783097668551759459736197529600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2)))) = N3.frac (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131) (1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G026082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G026082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G026082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1041921418955 : Int) * 549755813888 - (520960709477 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G026082F01LogUp - q11EdgeS002G026082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041921418954 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (520960709477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1041921418954 : Int) = (1 : Int) * 1099511627776 * (520960709477 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082F01LogUp - q11EdgeS002G026082F01LogDown) / q11EdgeS002G026082F01LogDown) = N3.frac (1) (1041921418954) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18704455511955865802469541825841217776270632497597509568795877566552089809630213335364678758780805617186633605639994508429852047848547839968720977920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8783935948354272262836350410574169598344394894604726873594710707799201519286525645286307211227997944273391927656079910151294872174504 : Int) * 1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 - (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131 : Int) * 163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625) * (18704455511955865802469541825841217776270632497597509568795877566552089809630213335364678758780805617186633605639994508429852047848547839968720977920000000000 : Int) = (-1006291844193209785274795972254537498759001230871826903413095819144862455825696436429317097231960154054415624814455943243647358628454996225189087193004294339 : Int) * 163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 * 1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) = N3.frac (-1006291844193209785274795972254537498759001230871826903413095819144862455825696436429317097231960154054415624814455943243647358628454996225189087193004294339) (18704455511955865802469541825841217776270632497597509568795877566552089809630213335364678758780805617186633605639994508429852047848547839968720977920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18704455511955865802469541825841217776270632497597509568795877566552089809630213335364678758780805617186633605639994508429852047848547839968720977920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1006291844193209785274795972254537498759001230871826903413095819144862455825696436429317097231960154054415624814455943243647358628454996225189087193004294339 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 18704455511955865802469541825841217776270632497597509568795877566552089809630213335364678758780805617186633605639994508429852047848547839968720977920000000000) * (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 : Int) = (2483079617377506708640652222465272159196678386494932383003542496234893295471201961992276271751820361188632112936539357474496761027200502555702963214697589765313129897 : Int) * 18704455511955865802469541825841217776270632497597509568795877566552089809630213335364678758780805617186633605639994508429852047848547839968720977920000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) + ((q11EdgeS002G026082F01LogK : Rat) * L2.lo)) = N3.frac (2483079617377506708640652222465272159196678386494932383003542496234893295471201961992276271751820361188632112936539357474496761027200502555702963214697589765313129897) (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8783935948354272262836350410574169598344394894604726873594710707799201519286525645286307211227997944273391927656079910151294872174504 : Int) * 1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 + (9357127539952991381717175357969130215782418233848483392748554090994692474098675383854516876388902326035440439475147493934683119455765131 : Int) * 163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625) * (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 : Int) = (-5031459220966048924932982220119926821010561149231888463834986687711645836645204852133402845148604761158482525108388758008778965463102267060004235568833641521 : Int) * 163271460574728358203308983563376577002775189973940852986694744535685400529688569997964795536333846842362529357054900719398380322265625 * 1214575033243887389770749469210468686770820292051786335636095945880005831794169697101602516803948416700430753612986656391548834275879729868098764800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) = N3.frac (-5031459220966048924932982220119926821010561149231888463834986687711645836645204852133402845148604761158482525108388758008778965463102267060004235568833641521) (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041921418954 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5031459220966048924932982220119926821010561149231888463834986687711645836645204852133402845148604761158482525108388758008778965463102267060004235568833641521 : Int) * 1041921418954 + (1 : Int) * 93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000) * (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 : Int) = (-5031459220876289490240039927311352689376935044712292285636169016567172511727976884105284639042202766484833801661883806845336955163410373776228133168833641521 : Int) * 93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 * 1041921418954 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) + ((q11EdgeS002G026082F01LogUp - q11EdgeS002G026082F01LogDown) / q11EdgeS002G026082F01LogDown)) = N3.frac (-5031459220876289490240039927311352689376935044712292285636169016567172511727976884105284639042202766484833801661883806845336955163410373776228133168833641521) (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5031459220876289490240039927311352689376935044712292285636169016567172511727976884105284639042202766484833801661883806845336955163410373776228133168833641521 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000) * (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 : Int) = (2483079617378383265637800943600042199435618444562936939516772210386349252099877966380678055377896555236430334592652756124073250383564413664280251727912031044349989463 : Int) * 93522277559779329012347709129206088881353162487987547843979387832760449048151066676823393793904028085933168028199972542149260239242739199843604889600000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) + ((q11EdgeS002G026082F01LogUp - q11EdgeS002G026082F01LogDown) / q11EdgeS002G026082F01LogDown)) + ((q11EdgeS002G026082F01LogK : Rat) * L2.hi)) = N3.frac (2483079617378383265637800943600042199435618444562936939516772210386349252099877966380678055377896555236430334592652756124073250383564413664280251727912031044349989463) (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989340275744 : Int) * 913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 ≤ (2483079617377506708640652222465272159196678386494932383003542496234893295471201961992276271751820361188632112936539357474496761027200502555702963214697589765313129897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 563301709331970725474210940092154512643197896829139972152650874526877916616964584565571243178763515911216021150251494711732363573168641921504914443317275395801219072 rfl
  have hInt115 : (2483079617377506708640652222465272159196678386494932383003542496234893295471201961992276271751820361188632112936539357474496761027200502555702963214697589765313129897 : Int) * 1099511627776 < ((2989340275744 : Int)+1) * 913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350001782462749284411997156872748699088766580592613424761210334777423343618885675950282211839830508365475072875138862145194005950686233076967789556682724604198780927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) + ((q11EdgeS002G026082F01LogK : Rat) * L2.lo))) = N3.frac (2989340275744) 1099511627776 := root129_rdn_cert (2989340275744 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989340275746 : Int)-1) * 913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 < (2483079617378383265637800943600042199435618444562936939516772210386349252099877966380678055377896555236430334592652756124073250383564413664280251727912031044349989463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613782828310683681235703657681254528154885055453572460917311138389387441184478773858497625457634533545822377964307163090028441662896935591829427307502162311578124287 rfl
  have hInt119 : (2483079617378383265637800943600042199435618444562936939516772210386349252099877966380678055377896555236430334592652756124073250383564413664280251727912031044349989463 : Int) * 1099511627776 ≤ (2989340275746 : Int) * 913303491794720009886208096964903211731964477421753396913861209304301260235850260515853455018594024276691094025390356856926369523854874998472704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299520663484036328650504439283648683577079421968180935996550070914913819051371486657355829560959490730868716061083193766897927860957939406643276692497837688421875712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) + ((q11EdgeS002G026082F01LogUp - q11EdgeS002G026082F01LogDown) / q11EdgeS002G026082F01LogDown)) + ((q11EdgeS002G026082F01LogK : Rat) * L2.hi))) = N3.frac (2989340275746) 1099511627776 := root129_rup_cert (2989340275746 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082F01LogPositive.lo = N3.frac (93416883617) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G026082F01LogPositive.hi = N3.frac (1494670137873) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989340275744 : Int) * 34359738368 = (93416883617 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) + ((q11EdgeS002G026082F01LogK : Rat) * L2.lo))) = q11EdgeS002G026082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989340275746 : Int) * 549755813888 = (1494670137873 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082F01LogY * q11EdgeS002G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082F01LogY) * q11EdgeS002G026082F01LogP6) / ((1 : Rat) - (q11EdgeS002G026082F01LogY ^ 2))))) + ((q11EdgeS002G026082F01LogUp - q11EdgeS002G026082F01LogDown) / q11EdgeS002G026082F01LogDown)) + ((q11EdgeS002G026082F01LogK : Rat) * L2.hi))) = q11EdgeS002G026082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082F01LogValue : QI := ⟨((93416883617 : Rat) / 34359738368), ((1494670137873 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082F01LogValue_exact : logI q11EdgeS002G026082F01LogArgument = q11EdgeS002G026082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082F01LogArgument q11EdgeS002G026082F01LogK q11EdgeS002G026082F01LogPositive q11EdgeS002G026082F01LogValue q11EdgeS002G026082F01LogK_exact q11EdgeS002G026082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F01LogArgument = N3.frac (384146711779359237450033297175183480300764041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (384146711779359237450033297175183480300764041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384146711779359237450033297175183480300764040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F01LogPositive.lo = N3.frac (93416883617) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G026082F01LogPositive.hi = N3.frac (1494670137873) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G026082F01LogValue.lo = N3.frac (93416883617) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G026082F01LogValue.hi = N3.frac (1494670137873) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93416883617 : Int) * 34359738368 = (93416883617 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G026082F01LogPositive.lo = q11EdgeS002G026082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1494670137873 : Int) * 549755813888 = (1494670137873 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G026082F01LogPositive.hi = q11EdgeS002G026082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082F01AtanMagnitude : Rat := ((19577232787276224010429 : Rat) / 937373016550000000000)
def q11EdgeS002G026082F01AtanReduced : Rat := ((937373016550000000000 : Rat) / 19577232787276224010429)
def q11EdgeS002G026082F01AtanRatio : Rat := ((937373016550000000000 : Rat) / 19577232787276224010429)
def q11EdgeS002G026082F01AtanDown : Rat := ((13161366349 : Rat) / 274877906944)
def q11EdgeS002G026082F01AtanUp : Rat := ((52645465397 : Rat) / 1099511627776)
def q11EdgeS002G026082F01AtanIndex : Nat := 0
theorem q11EdgeS002G026082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082F01AtanArgument = q11EdgeS002G026082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082F01AtanArgument = N3.frac (19577232787276224010429) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (19577232787276224010429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19577232787276224010429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082F01AtanMagnitude = N3.frac (19577232787276224010429) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19577232787276224010429 : Int) * 937373016550000000000 = (19577232787276224010429 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082F01AtanArgument = q11EdgeS002G026082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082F01AtanMagnitude = q11EdgeS002G026082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G026082F01AtanMagnitude = N3.frac (19577232787276224010429) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (19577232787276224010429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18639859770726224010428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (19577232787276224010429 : Int) = (937373016550000000000 : Int) * 1 * (19577232787276224010429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082F01AtanMagnitude) = N3.frac (937373016550000000000) (19577232787276224010429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082F01AtanReduced = N3.frac (937373016550000000000) (19577232787276224010429) := rfl
  have hInt14 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 19577232787276224010429 = (937373016550000000000 : Int) * 19577232787276224010429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082F01AtanMagnitude) = q11EdgeS002G026082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082F01AtanIndex_exact : atIdx q11EdgeS002G026082F01AtanReduced = q11EdgeS002G026082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G026082F01AtanReduced = N3.frac (937373016550000000000) (19577232787276224010429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19577232787276224010429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19577232787276224010428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 19577232787276224010429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12078248654876224010428 rfl
  have hBridge13 : q11EdgeS002G026082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082F01AtanIndex]
theorem q11EdgeS002G026082F01AtanRatio_exact : (q11EdgeS002G026082F01AtanReduced - (q11EdgeS002G026082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082F01AtanReduced * ((q11EdgeS002G026082F01AtanIndex : Rat) / 4)) = q11EdgeS002G026082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G026082F01AtanReduced = N3.frac (937373016550000000000) (19577232787276224010429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 19577232787276224010429) * (19577232787276224010429 : Int) = (937373016550000000000 : Int) * 19577232787276224010429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082F01AtanReduced - ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (19577232787276224010429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19577232787276224010429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082F01AtanReduced * ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082F01AtanReduced * ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (19577232787276224010429 : Int) = (937373016550000000000 : Int) * 19577232787276224010429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F01AtanReduced - ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F01AtanReduced * ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (19577232787276224010429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082F01AtanRatio = N3.frac (937373016550000000000) (19577232787276224010429) := rfl
  have hInt35 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19577232787276224010429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 19577232787276224010429 = (937373016550000000000 : Int) * 19577232787276224010429 := rfl
  have hBridge38 : ((q11EdgeS002G026082F01AtanReduced - ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082F01AtanReduced * ((q11EdgeS002G026082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082F01AtanDown_exact : rdn q11EdgeS002G026082F01AtanRatio = q11EdgeS002G026082F01AtanDown := by
  have hBridge1 : q11EdgeS002G026082F01AtanRatio = N3.frac (937373016550000000000) (19577232787276224010429) := rfl
  have hInt2 : 0 < (19577232787276224010429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52645465396 : Int) * 19577232787276224010429 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8202807458215737385116 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((52645465396 : Int)+1) * 19577232787276224010429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11374425329060486625312 rfl
  have hBridge5 : (rdn q11EdgeS002G026082F01AtanRatio) = N3.frac (52645465396) 1099511627776 := root129_rdn_cert (52645465396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52645465396 : Int) * 274877906944 = (13161366349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082F01AtanRatio) = q11EdgeS002G026082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082F01AtanUp_exact : rup q11EdgeS002G026082F01AtanRatio = q11EdgeS002G026082F01AtanUp := by
  have hBridge1 : q11EdgeS002G026082F01AtanRatio = N3.frac (937373016550000000000) (19577232787276224010429) := rfl
  have hInt2 : 0 < (19577232787276224010429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52645465397 : Int)-1) * 19577232787276224010429 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8202807458215737385115 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (52645465397 : Int) * 19577232787276224010429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11374425329060486625313 rfl
  have hBridge5 : (rup q11EdgeS002G026082F01AtanRatio) = N3.frac (52645465397) 1099511627776 := root129_rup_cert (52645465397 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082F01AtanUp = N3.frac (52645465397) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52645465397 : Int) * 1099511627776 = (52645465397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082F01AtanRatio) = q11EdgeS002G026082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082F01AtanH0 : Rat := ((8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G026082F01AtanH1 : Rat := ((37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G026082F01AtanH2 : Rat := ((298443244313519512807442937986780705624202442190892448896618055939757533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G026082F01AtanH3 : Rat := ((564184181318117706979473508746115520673885438895 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G026082F01AtanH4 : Rat := ((829577506907504251302287 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G026082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082F01AtanP1 : Rat := ((173221564172589589801 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G026082F01AtanP2 : Rat := ((30005710294398573380682504035677443219601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G026082F01AtanP3 : Rat := ((5197636071305294551768483464267949702955577670383405352889401 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G026082F01AtanP4 : Rat := ((900342650271376521219477644917835082837157466571692902329941076495853368710599201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G026082F01AtanP5 : Rat := ((155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G026082F01AtanP6 : Rat := ((27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G026082F01AtanH6_exact : hsum (-q11EdgeS002G026082F01AtanDown ^ 2) 6 0 = q11EdgeS002G026082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge8 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (-173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082F01AtanH5_exact : hsum (-q11EdgeS002G026082F01AtanDown ^ 2) 5 1 = q11EdgeS002G026082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge8 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (-173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-173221564172589589801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH6)) = q11EdgeS002G026082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F01AtanDown ^ 2) 5 0 q11EdgeS002G026082F01AtanH6 q11EdgeS002G026082F01AtanH5 q11EdgeS002G026082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78a32d967a35a667 : q11EdgeS002G026082F01AtanH4 = N3.frac (829577506907504251302287) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanH4_exact : hsum (-q11EdgeS002G026082F01AtanDown ^ 2) 4 2 = q11EdgeS002G026082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge8 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (-173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F01AtanH4 = N3.frac (829577506907504251302287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_78a32d967a35a667
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-173221564172589589801 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-173221564172589589801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH5) = N3.frac (-173221564172589589801) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-173221564172589589801 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829577506907504251302287 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH5)) = N3.frac (829577506907504251302287) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829577506907504251302287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829577506907504251302287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH5)) = q11EdgeS002G026082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F01AtanDown ^ 2) 4 1 q11EdgeS002G026082F01AtanH5 q11EdgeS002G026082F01AtanH4 q11EdgeS002G026082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d42f14241d4309b7 : q11EdgeS002G026082F01AtanH3 = N3.frac (564184181318117706979473508746115520673885438895) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanH3_exact : hsum (-q11EdgeS002G026082F01AtanDown ^ 2) 3 3 = q11EdgeS002G026082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge8 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (-173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F01AtanH3 = N3.frac (564184181318117706979473508746115520673885438895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d42f14241d4309b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F01AtanH4 = N3.frac (829577506907504251302287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_78a32d967a35a667
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-173221564172589589801 : Int) * (829577506907504251302287 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-143700713348915131372533593697793333383174887 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH4) = N3.frac (-143700713348915131372533593697793333383174887) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-143700713348915131372533593697793333383174887 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564184181318117706979473508746115520673885438895 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH4)) = N3.frac (564184181318117706979473508746115520673885438895) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564184181318117706979473508746115520673885438895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564184181318117706979473508746115520673885438895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH4)) = q11EdgeS002G026082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F01AtanDown ^ 2) 3 2 q11EdgeS002G026082F01AtanH4 q11EdgeS002G026082F01AtanH3 q11EdgeS002G026082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d68980412c8dfca4 : q11EdgeS002G026082F01AtanH2 = N3.frac (298443244313519512807442937986780705624202442190892448896618055939757533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanH2_exact : hsum (-q11EdgeS002G026082F01AtanDown ^ 2) 2 4 = q11EdgeS002G026082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge8 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (-173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F01AtanH2 = N3.frac (298443244313519512807442937986780705624202442190892448896618055939757533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d68980412c8dfca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F01AtanH3 = N3.frac (564184181318117706979473508746115520673885438895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d42f14241d4309b7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-173221564172589589801 : Int) * (564184181318117706979473508746115520673885438895 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-97728866369356247164985059618591857017243033247483754771754900709895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH3) = N3.frac (-97728866369356247164985059618591857017243033247483754771754900709895) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-97728866369356247164985059618591857017243033247483754771754900709895 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298443244313519512807442937986780705624202442190892448896618055939757533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH3)) = N3.frac (298443244313519512807442937986780705624202442190892448896618055939757533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298443244313519512807442937986780705624202442190892448896618055939757533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298443244313519512807442937986780705624202442190892448896618055939757533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH3)) = q11EdgeS002G026082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F01AtanDown ^ 2) 2 3 q11EdgeS002G026082F01AtanH3 q11EdgeS002G026082F01AtanH2 q11EdgeS002G026082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fda8c87c470f8bb2 : q11EdgeS002G026082F01AtanH1 = N3.frac (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanH1_exact : hsum (-q11EdgeS002G026082F01AtanDown ^ 2) 1 5 = q11EdgeS002G026082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge8 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (-173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F01AtanH1 = N3.frac (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fda8c87c470f8bb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F01AtanH2 = N3.frac (298443244313519512807442937986780705624202442190892448896618055939757533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d68980412c8dfca4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-173221564172589589801 : Int) * (298443244313519512807442937986780705624202442190892448896618055939757533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-51696805596730153467973255112871107720100706033148409709170797453699954977854436187869720933 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH2) = N3.frac (-51696805596730153467973255112871107720100706033148409709170797453699954977854436187869720933) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-51696805596730153467973255112871107720100706033148409709170797453699954977854436187869720933 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH2)) = N3.frac (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH2)) = q11EdgeS002G026082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F01AtanDown ^ 2) 1 4 q11EdgeS002G026082F01AtanH2 q11EdgeS002G026082F01AtanH1 q11EdgeS002G026082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed372b5b31f84025 : q11EdgeS002G026082F01AtanH0 = N3.frac (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanH0_exact : hsum (-q11EdgeS002G026082F01AtanDown ^ 2) 0 6 = q11EdgeS002G026082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge8 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (-173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082F01AtanH0 = N3.frac (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ed372b5b31f84025
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082F01AtanH1 = N3.frac (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fda8c87c470f8bb2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-173221564172589589801 : Int) * (37592728037064572720772903066692437308511035208913353502046704706615266464648607894081313787547 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6511871152095088767101544088060390149508614731051865886897631410195605182541687460093526221498839465839902392008147 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH1) = N3.frac (-6511871152095088767101544088060390149508614731051865886897631410195605182541687460093526221498839465839902392008147) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6511871152095088767101544088060390149508614731051865886897631410195605182541687460093526221498839465839902392008147 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH1)) = N3.frac (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082F01AtanDown ^ 2)) * q11EdgeS002G026082F01AtanH1)) = q11EdgeS002G026082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082F01AtanDown ^ 2) 0 5 q11EdgeS002G026082F01AtanH1 q11EdgeS002G026082F01AtanH0 q11EdgeS002G026082F01AtanH1_exact hBridge33
theorem q11EdgeS002G026082F01AtanP0_exact : (q11EdgeS002G026082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc1e8de4f49de021 : q11EdgeS002G026082F01AtanP1 = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanP1_exact : (q11EdgeS002G026082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G026082F01AtanP1 = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc1e8de4f49de021
  have hBridge2 : q11EdgeS002G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge10 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (173221564172589589801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01AtanP0 * (q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173221564172589589801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (173221564172589589801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F01AtanP0 * (q11EdgeS002G026082F01AtanDown ^ 2)) = q11EdgeS002G026082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01AtanDown ^ 2) 0 q11EdgeS002G026082F01AtanP0 q11EdgeS002G026082F01AtanP1 q11EdgeS002G026082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_891176a475d2949b : q11EdgeS002G026082F01AtanP2 = N3.frac (30005710294398573380682504035677443219601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanP2_exact : (q11EdgeS002G026082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G026082F01AtanP2 = N3.frac (30005710294398573380682504035677443219601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_891176a475d2949b
  have hBridge2 : q11EdgeS002G026082F01AtanP1 = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc1e8de4f49de021
  have hBridge3 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge10 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173221564172589589801 : Int) * (173221564172589589801 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (30005710294398573380682504035677443219601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01AtanP1 * (q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (30005710294398573380682504035677443219601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30005710294398573380682504035677443219601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (30005710294398573380682504035677443219601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F01AtanP1 * (q11EdgeS002G026082F01AtanDown ^ 2)) = q11EdgeS002G026082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01AtanDown ^ 2) 1 q11EdgeS002G026082F01AtanP1 q11EdgeS002G026082F01AtanP2 q11EdgeS002G026082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0eb305706913037c : q11EdgeS002G026082F01AtanP3 = N3.frac (5197636071305294551768483464267949702955577670383405352889401) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanP3_exact : (q11EdgeS002G026082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G026082F01AtanP3 = N3.frac (5197636071305294551768483464267949702955577670383405352889401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0eb305706913037c
  have hBridge2 : q11EdgeS002G026082F01AtanP2 = N3.frac (30005710294398573380682504035677443219601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_891176a475d2949b
  have hBridge3 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge10 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30005710294398573380682504035677443219601 : Int) * (173221564172589589801 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5197636071305294551768483464267949702955577670383405352889401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01AtanP2 * (q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (5197636071305294551768483464267949702955577670383405352889401) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5197636071305294551768483464267949702955577670383405352889401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5197636071305294551768483464267949702955577670383405352889401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F01AtanP2 * (q11EdgeS002G026082F01AtanDown ^ 2)) = q11EdgeS002G026082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01AtanDown ^ 2) 2 q11EdgeS002G026082F01AtanP2 q11EdgeS002G026082F01AtanP3 q11EdgeS002G026082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24aee533d1faf04c : q11EdgeS002G026082F01AtanP4 = N3.frac (900342650271376521219477644917835082837157466571692902329941076495853368710599201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanP4_exact : (q11EdgeS002G026082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G026082F01AtanP4 = N3.frac (900342650271376521219477644917835082837157466571692902329941076495853368710599201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24aee533d1faf04c
  have hBridge2 : q11EdgeS002G026082F01AtanP3 = N3.frac (5197636071305294551768483464267949702955577670383405352889401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0eb305706913037c
  have hBridge3 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge10 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5197636071305294551768483464267949702955577670383405352889401 : Int) * (173221564172589589801 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (900342650271376521219477644917835082837157466571692902329941076495853368710599201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01AtanP3 * (q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (900342650271376521219477644917835082837157466571692902329941076495853368710599201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (900342650271376521219477644917835082837157466571692902329941076495853368710599201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (900342650271376521219477644917835082837157466571692902329941076495853368710599201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F01AtanP3 * (q11EdgeS002G026082F01AtanDown ^ 2)) = q11EdgeS002G026082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01AtanDown ^ 2) 3 q11EdgeS002G026082F01AtanP3 q11EdgeS002G026082F01AtanP4 q11EdgeS002G026082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_27d7a2823306b1c1 : q11EdgeS002G026082F01AtanP5 = N3.frac (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanP5_exact : (q11EdgeS002G026082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G026082F01AtanP5 = N3.frac (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_27d7a2823306b1c1
  have hBridge2 : q11EdgeS002G026082F01AtanP4 = N3.frac (900342650271376521219477644917835082837157466571692902329941076495853368710599201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24aee533d1faf04c
  have hBridge3 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge10 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (900342650271376521219477644917835082837157466571692902329941076495853368710599201 : Int) * (173221564172589589801 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01AtanP4 * (q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F01AtanP4 * (q11EdgeS002G026082F01AtanDown ^ 2)) = q11EdgeS002G026082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01AtanDown ^ 2) 4 q11EdgeS002G026082F01AtanP4 q11EdgeS002G026082F01AtanP5 q11EdgeS002G026082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b14d6c35485f0d2 : q11EdgeS002G026082F01AtanP6 = N3.frac (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanP6_exact : (q11EdgeS002G026082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G026082F01AtanP6 = N3.frac (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7b14d6c35485f0d2
  have hBridge2 : q11EdgeS002G026082F01AtanP5 = N3.frac (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_27d7a2823306b1c1
  have hBridge3 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161366349 : Int) * (13161366349 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (173221564172589589801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082F01AtanDown ^ 2) = (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanDown) := pow_two q11EdgeS002G026082F01AtanDown
  have hBridge10 : (q11EdgeS002G026082F01AtanDown ^ 2) = N3.frac (173221564172589589801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155958762171302634129199180044596063570980662969658225105744485069723047595638352357576688381508349001 : Int) * (173221564172589589801 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082F01AtanP5 * (q11EdgeS002G026082F01AtanDown ^ 2)) = N3.frac (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082F01AtanP5 * (q11EdgeS002G026082F01AtanDown ^ 2)) = q11EdgeS002G026082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082F01AtanDown ^ 2) 5 q11EdgeS002G026082F01AtanP5 q11EdgeS002G026082F01AtanP6 q11EdgeS002G026082F01AtanP5_exact hBridge19
def q11EdgeS002G026082F01AtanSeries : QI := ⟨((110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Rat) / (45045 * 2 ^ 494)), ((110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G026082F01AtanShifted : QI := ⟨((110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Rat) / (45045 * 2 ^ 494)), ((110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G026082F01AtanPositive : QI := ⟨((66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G026082F01AtanValue : QI := ⟨((1674503536641 : Rat) / 1099511627776), ((1674503536643 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6695ab478d78472f : q11EdgeS002G026082F01AtanSeries.lo = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_374be917caaf6375 : q11EdgeS002G026082F01AtanSeries.hi = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanSeries_exact : atser q11EdgeS002G026082F01AtanRatio = q11EdgeS002G026082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082F01AtanRatio q11EdgeS002G026082F01AtanDown q11EdgeS002G026082F01AtanUp q11EdgeS002G026082F01AtanH0 q11EdgeS002G026082F01AtanP6 q11EdgeS002G026082F01AtanSeries
    q11EdgeS002G026082F01AtanDown_exact q11EdgeS002G026082F01AtanUp_exact q11EdgeS002G026082F01AtanH0_exact q11EdgeS002G026082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F01AtanDown = N3.frac (13161366349) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G026082F01AtanUp = N3.frac (52645465397) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082F01AtanH0 = N3.frac (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ed372b5b31f84025
  have hBridge7 : q11EdgeS002G026082F01AtanP6 = N3.frac (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7b14d6c35485f0d2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13161366349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13161366349 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13161366349 : Int) * (8526485095754584315642078077599290974513072421029121428140654658946768515957322985574308509602015703996345471758811693 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (112220194014514428774374840738945918938215768022732638713365233867092070928213380262461916457220312869147046110984954060477918857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanH0) = N3.frac (112220194014514428774374840738945918938215768022732638713365233867092070928213380262461916457220312869147046110984954060477918857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13161366349 : Int) * (27015420729733936990196497753031789200531074951815954167517468668318235878264384642969343761523166815175586111739338138801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (355559849296397262026058528424406703111131302799627295621690721000865472111233332565169100421524088705165461577397878839547772607549 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanP6) = N3.frac (355559849296397262026058528424406703111131302799627295621690721000865472111233332565169100421524088705165461577397878839547772607549) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (355559849296397262026058528424406703111131302799627295621690721000865472111233332565169100421524088705165461577397878839547772607549 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (355559849296397262026058528424406703111131302799627295621690721000865472111233332565169100421524088705165461577397878839547772607549 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanP6) / (13 : Rat)) = N3.frac (355559849296397262026058528424406703111131302799627295621690721000865472111233332565169100421524088705165461577397878839547772607549) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((112220194014514428774374840738945918938215768022732638713365233867092070928213380262461916457220312869147046110984954060477918857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (355559849296397262026058528424406703111131302799627295621690721000865472111233332565169100421524088705165461577397878839547772607549 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanH0) - ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanP6) / (13 : Rat))) = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((112220194014514428774374840738945918938215768022732638713365233867092070928213380262461916457220312869147046110984954060477918857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (355559849296397262026058528424406703111131302799627295621690721000865472111233332565169100421524088705165461577397878839547772607549 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (110228535646376517859297436152961915984623919490573594879053480562812083779415553748606377761865988950072311668482520822682967777506193834100335602775461 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanH0) + ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanP6) / (13 : Rat))) = N3.frac (110228535646376517859297436152961915984623919490573594879053480562812083779415553748606377761865988950072311668482520822682967777506193834100335602775461) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52645465397 : Int) * 274877906944 - (13161366349 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G026082F01AtanUp - q11EdgeS002G026082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((110228535646376517859297436152961915984623919490573594879053480562812083779415553748606377761865988950072311668482520822682967777506193834100335602775461 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanH0) + ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F01AtanUp - q11EdgeS002G026082F01AtanDown)) = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082F01AtanSeries.lo = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6695ab478d78472f
  have hBridge52 : q11EdgeS002G026082F01AtanSeries.hi = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_374be917caaf6375
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanH0) - ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanP6) / (13 : Rat))) = q11EdgeS002G026082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanH0) + ((q11EdgeS002G026082F01AtanDown * q11EdgeS002G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G026082F01AtanUp - q11EdgeS002G026082F01AtanDown)) = q11EdgeS002G026082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b0a735c5ce6794e9 : q11EdgeS002G026082F01AtanShifted.lo = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a273037b46767f26 : q11EdgeS002G026082F01AtanShifted.hi = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanShifted_exact : atanS q11EdgeS002G026082F01AtanReduced = q11EdgeS002G026082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082F01AtanReduced q11EdgeS002G026082F01AtanRatio q11EdgeS002G026082F01AtanIndex q11EdgeS002G026082F01AtanSeries q11EdgeS002G026082F01AtanShifted
    q11EdgeS002G026082F01AtanIndex_exact q11EdgeS002G026082F01AtanRatio_exact q11EdgeS002G026082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F01AtanSeries.lo = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6695ab478d78472f
  have hBridge5 : q11EdgeS002G026082F01AtanSeries.hi = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_374be917caaf6375
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082F01AtanSeries.lo) = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082F01AtanSeries.hi) = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082F01AtanShifted.lo = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0a735c5ce6794e9
  have hBridge17 : q11EdgeS002G026082F01AtanShifted.hi = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a273037b46767f26
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082F01AtanSeries.lo) = q11EdgeS002G026082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082F01AtanSeries.hi) = q11EdgeS002G026082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e6ac08beae1db857 : q11EdgeS002G026082F01AtanPositive.lo = N3.frac (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a6fcfe102737b4d : q11EdgeS002G026082F01AtanPositive.hi = N3.frac (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082F01AtanPositive_exact : atanP q11EdgeS002G026082F01AtanMagnitude = q11EdgeS002G026082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082F01AtanMagnitude q11EdgeS002G026082F01AtanReduced q11EdgeS002G026082F01AtanShifted q11EdgeS002G026082F01AtanPositive
    q11EdgeS002G026082F01AtanReduced_exact q11EdgeS002G026082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F01AtanMagnitude = N3.frac (19577232787276224010429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (19577232787276224010429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18639859770726224010428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082F01AtanShifted.lo = N3.frac (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0a735c5ce6794e9
  have hBridge24 : q11EdgeS002G026082F01AtanShifted.hi = N3.frac (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a273037b46767f26
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (110228535648471906680794755345588750603908090002571020484951736052436386244829435139522730367064598606354006376366331880971240416547222066443436222264741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F01AtanShifted.hi) = N3.frac (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (110228535646376515395267680528928890144038317509435142318913552161394925121098857212608656031018994273450445747320586095886319046138893476034271432460891 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F01AtanShifted.lo) = N3.frac (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082F01AtanPositive.lo = N3.frac (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6ac08beae1db857
  have hBridge46 : q11EdgeS002G026082F01AtanPositive.hi = N3.frac (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a6fcfe102737b4d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082F01AtanShifted.hi) = q11EdgeS002G026082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082F01AtanShifted.lo) = q11EdgeS002G026082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082F01AtanValue_exact : atanI q11EdgeS002G026082F01AtanArgument = q11EdgeS002G026082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082F01AtanArgument q11EdgeS002G026082F01AtanMagnitude q11EdgeS002G026082F01AtanPositive q11EdgeS002G026082F01AtanValue
    q11EdgeS002G026082F01AtanMagnitude_exact q11EdgeS002G026082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F01AtanArgument = N3.frac (19577232787276224010429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (19577232787276224010429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19577232787276224010429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082F01AtanPositive.lo = N3.frac (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6ac08beae1db857
  have hBridge10 : q11EdgeS002G026082F01AtanPositive.hi = N3.frac (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a6fcfe102737b4d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674503536641 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14736718003443687615815088362862967738784383173692096971697211408677787408658906245583024170084507009116995093075355015792943335193328226095365303451384978296052645888 rfl
  have hInt13 : (66923827976913084766912109236877055326296153777585840305042538690379334337168315850840987185688835145252976373401607782757321825009077412432032168376805191467657446063 : Int) * 1099511627776 < ((1674503536641 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29206770574363771778742426392147399836979867868915285994068640230798734458571200741391722208820179191162506192038320399308761059954653277536460002148615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G026082F01AtanPositive.lo) = N3.frac (1674503536641) 1099511627776 := root129_rdn_cert (1674503536641 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674503536643 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14736769919474871562041884979345513815941999332641021596018926434562685240244591772340559398769671716454198414904803839441015804665891755636429647146226466087675887615 rfl
  have hInt17 : (66923827976953051184168399609466178462728737732226673510529204944734855175408143986123370297345191451307989430038367270755730923735219683825342447970568971361304853841 : Int) * 1099511627776 ≤ (1674503536643 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29206718658332587832515629775664853759822251709966361369746925204913836626985515214634186980135014483825302870208871575660688590482089747995395658453773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G026082F01AtanPositive.hi) = N3.frac (1674503536643) 1099511627776 := root129_rup_cert (1674503536643 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082F01AtanValue.lo = N3.frac (1674503536641) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G026082F01AtanValue.hi = N3.frac (1674503536643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674503536641 : Int) * 1099511627776 = (1674503536641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082F01AtanPositive.lo) = q11EdgeS002G026082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674503536643 : Int) * 1099511627776 = (1674503536643 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082F01AtanPositive.hi) = q11EdgeS002G026082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082F01 : EV := ⟨⟨((1848758265389 : Rat) / 1099511627776), ((924379132697 : Rat) / 549755813888)⟩, ⟨((93416883617 : Rat) / 68719476736), ((1494670137873 : Rat) / 1099511627776)⟩, ⟨((1674503536641 : Rat) / 1099511627776), ((1674503536643 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G026082F01AtU_exact : edge q11EdgeS002G026082F01U q11EdgeS002G026082Y = q11EdgeS002G026082F01 := by
  refine q11Edge082_exact q11EdgeS002G026082F01U q11EdgeS002G026082Y q11EdgeS002G026082F01LogArgument q11EdgeS002G026082F01AtanArgument q11EdgeS002G026082F01LogValue q11EdgeS002G026082F01AtanValue q11EdgeS002G026082F01
    q11EdgeS002G026082F01LogArgument_exact q11EdgeS002G026082F01AtanArgument_exact q11EdgeS002G026082F01LogValue_exact q11EdgeS002G026082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082F01U = N3.frac (19577232787276224010429) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (19577232787276224010429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19577232787276224010429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082F01LogValue.lo = N3.frac (93416883617) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G026082F01LogValue.hi = N3.frac (1494670137873) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93416883617 : Int) * (68719476736 : Int) = (93416883617 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.lo) = N3.frac (93416883617) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1494670137873 : Int) * (1099511627776 : Int) = (1494670137873 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.hi) = N3.frac (1494670137873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082F01AtanValue.lo = N3.frac (1674503536641) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G026082F01AtanValue.hi = N3.frac (1674503536643) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93416883617 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (24697406881 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.lo) - (1 : Rat)) = N3.frac (24697406881) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345900223710325168684694241280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19577232787276224010429 : Int) * (24697406881 : Int) * (345900223710325168684694241280000 : Int) = (483506883751414624122866600361949 : Int) * 5033510732905781605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.lo) - (1 : Rat))) = N3.frac (483506883751414624122866600361949) (345900223710325168684694241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (1674503536641 : Int) * (8647505592758129217117356032 : Int) = (2452553799007527538138359375 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.lo) = N3.frac (2452553799007527538138359375) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345900223710325168684694241280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345900223710325168684694241280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((483506883751414624122866600361949 : Int) * 8647505592758129217117356032 + (2452553799007527538138359375 : Int) * 345900223710325168684694241280000) * (345900223710325168684694241280000 : Int) = (581609035711715725648400975361949 : Int) * 345900223710325168684694241280000 * 8647505592758129217117356032 := rfl
  have hBridge57 : ((q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.lo)) = N3.frac (581609035711715725648400975361949) (345900223710325168684694241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1494670137873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395158510097 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.hi) - (1 : Rat)) = N3.frac (395158510097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (325553151727364864644418109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19577232787276224010429 : Int) * (395158510097 : Int) * (325553151727364864644418109440000 : Int) = (455065302355424189338420107635389 : Int) * 5033510732905781605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.hi) - (1 : Rat))) = N3.frac (455065302355424189338420107635389) (325553151727364864644418109440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (1674503536643 : Int) * (8647505592758129217117356032 : Int) = (2452553799010456828815078125 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.hi) = N3.frac (2452553799010456828815078125) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (325553151727364864644418109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((455065302355424189338420107635389 : Int) * 8647505592758129217117356032 + (2452553799010456828815078125 : Int) * 325553151727364864644418109440000) * (5534403579365202698955107860480000 : Int) = (9305744571408903589194791829801613 : Int) * 325553151727364864644418109440000 * 8647505592758129217117356032 := rfl
  have hBridge77 : ((q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.hi)) = N3.frac (9305744571408903589194791829801613) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345900223710325168684694241280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1848758265389 : Int) * 345900223710325168684694241280000 ≤ (581609035711715725648400975361949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250463714786241289112376703975424 rfl
  have hInt80 : (581609035711715725648400975361949 : Int) * 1099511627776 < ((1848758265389 : Int)+1) * 345900223710325168684694241280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95436508924083879572317537304575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.lo))) = N3.frac (1848758265389) 1099511627776 := root129_rdn_cert (1848758265389 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5534403579365202698955107860480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1848758265394 : Int)-1) * 5534403579365202698955107860480000 < (9305744571408903589194791829801613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5456505270927188208412800411762687 rfl
  have hInt84 : (9305744571408903589194791829801613 : Int) * 1099511627776 ≤ (1848758265394 : Int) * 5534403579365202698955107860480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77898308438014490542307448717312 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.hi))) = N3.frac (1848758265394) 1099511627776 := root129_rup_cert (1848758265394 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082F01.g.lo = N3.frac (1848758265389) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1848758265389 : Int) * 1099511627776 = (1848758265389 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.lo))) = q11EdgeS002G026082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082F01.g.hi = N3.frac (924379132697) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1848758265394 : Int) * 549755813888 = (924379132697 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082F01AtanValue.hi))) = q11EdgeS002G026082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082F01.l.lo = N3.frac (93416883617) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93416883617 : Int) * 68719476736 = (93416883617 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.lo) = q11EdgeS002G026082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082F01.l.hi = N3.frac (1494670137873) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1494670137873 : Int) * 1099511627776 = (1494670137873 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082F01LogValue.hi) = q11EdgeS002G026082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082F01.a.lo = N3.frac (1674503536641) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674503536641 : Int) * 1099511627776 = (1674503536641 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G026082F01AtanValue.lo = q11EdgeS002G026082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082F01.a.hi = N3.frac (1674503536643) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674503536643 : Int) * 1099511627776 = (1674503536643 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G026082F01AtanValue.hi = q11EdgeS002G026082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082F01_exact : edge (q11EdgeS002G026082X + frequencyEdge 1) q11EdgeS002G026082Y = q11EdgeS002G026082F01 := by
  rw [q11EdgeS002G026082F01U_exact]
  exact q11EdgeS002G026082F01AtU_exact

end Li2Lean.P0.Q11Data
end
