/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082P04U : Rat := ((8273834182168400731691 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082P04LogArgument : Rat := ((68694181248038964663728471729958064171719481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082P04AtanArgument : Rat := ((8273834182168400731691 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082P04U_exact : q11EdgeS001G015082X - pinnedEdge 4 = q11EdgeS001G015082P04U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (24 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (8273834182168400731691 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 4) = N3.frac (8273834182168400731691) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P04U = N3.frac (8273834182168400731691) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8273834182168400731691 : Int) * 5009071115120639045000 = (8273834182168400731691 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 4) = q11EdgeS001G015082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P04LogArgument_exact : q11EdgeS001G015082P04U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P04LogArgument := by
  have hBridge1 : q11EdgeS001G015082P04U = N3.frac (8273834182168400731691) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8273834182168400731691 : Int) * (8273834182168400731691 : Int) * (25090793436335922336315924129178512025000000 : Int) = (68456332074018248584305971729958064171719481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082P04U * q11EdgeS001G015082P04U) = N3.frac (68456332074018248584305971729958064171719481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04U ^ 2) = (q11EdgeS001G015082P04U * q11EdgeS001G015082P04U) := pow_two q11EdgeS001G015082P04U
  have hBridge8 : (q11EdgeS001G015082P04U ^ 2) = N3.frac (68456332074018248584305971729958064171719481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68456332074018248584305971729958064171719481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (68694181248038964663728471729958064171719481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P04U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (68694181248038964663728471729958064171719481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P04LogArgument = N3.frac (68694181248038964663728471729958064171719481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68694181248038964663728471729958064171719481 : Int) * 25090793436335922336315924129178512025000000 = (68694181248038964663728471729958064171719481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082P04U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P04AtanArgument_exact : q11EdgeS001G015082P04U / q11EdgeS001G015082Y = q11EdgeS001G015082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P04U = N3.frac (8273834182168400731691) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8273834182168400731691 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (8273834182168400731691 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P04U / q11EdgeS001G015082Y) = N3.frac (8273834182168400731691) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P04AtanArgument = N3.frac (8273834182168400731691) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8273834182168400731691 : Int) * 487697830650000000000 = (8273834182168400731691 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P04U / q11EdgeS001G015082Y) = q11EdgeS001G015082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P04LogK : Int := 2
def q11EdgeS001G015082P04LogDown : Rat := ((752567383275 : Rat) / 1099511627776)
def q11EdgeS001G015082P04LogUp : Rat := ((188141845819 : Rat) / 274877906944)
def q11EdgeS001G015082P04LogY : Rat := ((-346944244501 : Rat) / 1852079011051)
theorem q11EdgeS001G015082P04LogK_exact : logRed q11EdgeS001G015082P04LogArgument = q11EdgeS001G015082P04LogK := by
  have hBridge1 : q11EdgeS001G015082P04LogArgument = N3.frac (68694181248038964663728471729958064171719481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9534650768517421509840782468004725764718921 : Int) * 68694181248038964663728471729958064171719481 + (-26104197529312471475159977583169010337497489 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P04LogArgument.num = (68694181248038964663728471729958064171719481 : Int) ∧ q11EdgeS001G015082P04LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (9534650768517421509840782468004725764718921) (-26104197529312471475159977583169010337497489) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68694181248038964663728471729958064171719481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68694181248038964663728471729958064171719481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68694181248038964663728471729958064171719481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50181586872671844672631848258357024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68694181248038964663728471729958064171719481 : Int) * 1 * (50181586872671844672631848258357024050000000 : Int) = (68694181248038964663728471729958064171719481 : Int) * 25090793436335922336315924129178512025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P04LogArgument / pow2z (1 : Int)) = N3.frac (68694181248038964663728471729958064171719481) (50181586872671844672631848258357024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50181586872671844672631848258357024050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50181586872671844672631848258357024049999999 rfl
  have hInt41 : (4 : Int) * 50181586872671844672631848258357024050000000 < (68694181248038964663728471729958064171719481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5356196253429515300658022156446096315158442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68694181248038964663728471729958064171719481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G015082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G015082P04LogDown_exact : rdn (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK) = q11EdgeS001G015082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogArgument = N3.frac (68694181248038964663728471729958064171719481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68694181248038964663728471729958064171719481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (68694181248038964663728471729958064171719481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK) = N3.frac (68694181248038964663728471729958064171719481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100363173745343689345263696516714048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752567383275 : Int) * 100363173745343689345263696516714048100000000 ≤ (68694181248038964663728471729958064171719481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63415739190238314645766361615666211659904256 rfl
  have hInt18 : (68694181248038964663728471729958064171719481 : Int) * 1099511627776 < ((752567383275 : Int)+1) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36947434555105374699497334901047836440095743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK)) = N3.frac (752567383275) 1099511627776 := root129_rdn_cert (752567383275 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P04LogDown = N3.frac (752567383275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752567383275 : Int) * 1099511627776 = (752567383275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK)) = q11EdgeS001G015082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P04LogUp_exact : rup (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK) = q11EdgeS001G015082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogArgument = N3.frac (68694181248038964663728471729958064171719481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68694181248038964663728471729958064171719481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (68694181248038964663728471729958064171719481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK) = N3.frac (68694181248038964663728471729958064171719481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100363173745343689345263696516714048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752567383276 : Int)-1) * 100363173745343689345263696516714048100000000 < (68694181248038964663728471729958064171719481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63415739190238314645766361615666211659904255 rfl
  have hInt18 : (68694181248038964663728471729958064171719481 : Int) * 1099511627776 ≤ (752567383276 : Int) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36947434555105374699497334901047836440095744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK)) = N3.frac (752567383276) 1099511627776 := root129_rup_cert (752567383276 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P04LogUp = N3.frac (188141845819) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752567383276 : Int) * 274877906944 = (188141845819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P04LogArgument / pow2z q11EdgeS001G015082P04LogK)) = q11EdgeS001G015082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P04LogY_exact : logCoordinate q11EdgeS001G015082P04LogDown = q11EdgeS001G015082P04LogY := by
  have hBridge1 : q11EdgeS001G015082P04LogDown = N3.frac (752567383275) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752567383275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346944244501 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P04LogDown - (1 : Rat)) = N3.frac (-346944244501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752567383275 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852079011051 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P04LogDown + (1 : Rat)) = N3.frac (1852079011051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346944244501 : Int) * 1099511627776 * (1852079011051 : Int) = (-346944244501 : Int) * 1099511627776 * (1852079011051 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P04LogDown - (1 : Rat)) / (q11EdgeS001G015082P04LogDown + (1 : Rat))) = N3.frac (-346944244501) (1852079011051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P04LogDown = ((q11EdgeS001G015082P04LogDown - (1 : Rat)) / (q11EdgeS001G015082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P04LogDown = N3.frac (-346944244501) (1852079011051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt23 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346944244501 : Int) * 1852079011051 = (-346944244501 : Int) * 1852079011051 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P04LogDown = q11EdgeS001G015082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P04LogH0 : Rat := ((1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908 : Rat) / 1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465)
def q11EdgeS001G015082P04LogH1 : Rat := ((163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443 : Rat) / 479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465)
def q11EdgeS001G015082P04LogH2 : Rat := ((28690616078064582806630139153209470780422842002369993277509895760484947400288 : Rat) / 139849300780404936875217223200565206777291561393102680961329167116179673420465)
def q11EdgeS001G015082P04LogH3 : Rat := ((1197564298396623359168876639529702683378036615922239 : Rat) / 8154010659606525870480575929471376427887116588576293)
def q11EdgeS001G015082P04LogH4 : Rat := ((38815496074063479000021620 : Rat) / 339589469654389367832335499)
def q11EdgeS001G015082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P04LogP1 : Rat := ((120370308792369668739001 : Rat) / 3430196663175650180124601)
def q11EdgeS001G015082P04LogP2 : Rat := ((14489011238770426779792735902170178589458478001 : Rat) / 11766249148061364892468363534590730776171885409201)
def q11EdgeS001G015082P04LogP3 : Rat := ((1744046756906910848395285386892145681535999063061180969226078369217001 : Rat) / 40360548565773430555618246233929352605278949896999330724770322400051853801)
def q11EdgeS001G015082P04LogP4 : Rat := ((209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001 : Rat) / 138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401)
def q11EdgeS001G015082P04LogP5 : Rat := ((25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001 : Rat) / 474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001)
def q11EdgeS001G015082P04LogP6 : Rat := ((3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001 : Rat) / 1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601)
theorem q11EdgeS001G015082P04LogH6_exact : hsum (q11EdgeS001G015082P04LogY ^ 2) 6 0 = q11EdgeS001G015082P04LogH6 := by
  have hBridge1 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt2 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge6 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge8 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P04LogH5_exact : hsum (q11EdgeS001G015082P04LogY ^ 2) 5 1 = q11EdgeS001G015082P04LogH5 := by
  have hBridge1 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt2 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge6 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge8 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120370308792369668739001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3430196663175650180124601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH6)) = q11EdgeS001G015082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 5 0 q11EdgeS001G015082P04LogH6 q11EdgeS001G015082P04LogH5 q11EdgeS001G015082P04LogH6_exact hBridge32
theorem q11EdgeS001G015082P04LogH4_exact : hsum (q11EdgeS001G015082P04LogY ^ 2) 4 2 = q11EdgeS001G015082P04LogH4 := by
  have hBridge1 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt2 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge6 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge8 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogH4 = N3.frac (38815496074063479000021620) (339589469654389367832335499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37732163294932151981370611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120370308792369668739001 : Int) * (1 : Int) * (37732163294932151981370611 : Int) = (120370308792369668739001 : Int) * 3430196663175650180124601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH5) = N3.frac (120370308792369668739001) (37732163294932151981370611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37732163294932151981370611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339589469654389367832335499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37732163294932151981370611 + (120370308792369668739001 : Int) * 9) * (339589469654389367832335499 : Int) = (38815496074063479000021620 : Int) * 9 * 37732163294932151981370611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH5)) = N3.frac (38815496074063479000021620) (339589469654389367832335499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339589469654389367832335499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339589469654389367832335499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38815496074063479000021620 : Int) * 339589469654389367832335499 = (38815496074063479000021620 : Int) * 339589469654389367832335499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH5)) = q11EdgeS001G015082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 4 1 q11EdgeS001G015082P04LogH5 q11EdgeS001G015082P04LogH4 q11EdgeS001G015082P04LogH5_exact hBridge32
theorem q11EdgeS001G015082P04LogH3_exact : hsum (q11EdgeS001G015082P04LogY ^ 2) 3 3 = q11EdgeS001G015082P04LogH3 := by
  have hBridge1 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt2 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge6 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge8 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogH3 = N3.frac (1197564298396623359168876639529702683378036615922239) (8154010659606525870480575929471376427887116588576293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P04LogH4 = N3.frac (38815496074063479000021620) (339589469654389367832335499) := rfl
  have hInt19 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339589469654389367832335499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1164858665658075124354367989924482346841016655510899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120370308792369668739001 : Int) * (38815496074063479000021620 : Int) * (1164858665658075124354367989924482346841016655510899 : Int) = (4672233248364033544929807086460048076717137201620 : Int) * 3430196663175650180124601 * 339589469654389367832335499 := rfl
  have hBridge23 : ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH4) = N3.frac (4672233248364033544929807086460048076717137201620) (1164858665658075124354367989924482346841016655510899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1164858665658075124354367989924482346841016655510899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8154010659606525870480575929471376427887116588576293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1164858665658075124354367989924482346841016655510899 + (4672233248364033544929807086460048076717137201620 : Int) * 7) * (8154010659606525870480575929471376427887116588576293 : Int) = (1197564298396623359168876639529702683378036615922239 : Int) * 7 * 1164858665658075124354367989924482346841016655510899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH4)) = N3.frac (1197564298396623359168876639529702683378036615922239) (8154010659606525870480575929471376427887116588576293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8154010659606525870480575929471376427887116588576293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8154010659606525870480575929471376427887116588576293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1197564298396623359168876639529702683378036615922239 : Int) * 8154010659606525870480575929471376427887116588576293 = (1197564298396623359168876639529702683378036615922239 : Int) * 8154010659606525870480575929471376427887116588576293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH4)) = q11EdgeS001G015082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 3 2 q11EdgeS001G015082P04LogH4 q11EdgeS001G015082P04LogH3 q11EdgeS001G015082P04LogH4_exact hBridge32
theorem q11EdgeS001G015082P04LogH2_exact : hsum (q11EdgeS001G015082P04LogY ^ 2) 2 4 = q11EdgeS001G015082P04LogH2 := by
  have hBridge1 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt2 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge6 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge8 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogH2 = N3.frac (28690616078064582806630139153209470780422842002369993277509895760484947400288) (139849300780404936875217223200565206777291561393102680961329167116179673420465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P04LogH3 = N3.frac (1197564298396623359168876639529702683378036615922239) (8154010659606525870480575929471376427887116588576293) := rfl
  have hInt19 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8154010659606525870480575929471376427887116588576293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27969860156080987375043444640113041355458312278620536192265833423235934684093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120370308792369668739001 : Int) * (1197564298396623359168876639529702683378036615922239 : Int) * (27969860156080987375043444640113041355458312278620536192265833423235934684093 : Int) = (144151184396719086317338902619285884992905944749891417048812467449802543239 : Int) * 3430196663175650180124601 * 8154010659606525870480575929471376427887116588576293 := rfl
  have hBridge23 : ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH3) = N3.frac (144151184396719086317338902619285884992905944749891417048812467449802543239) (27969860156080987375043444640113041355458312278620536192265833423235934684093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27969860156080987375043444640113041355458312278620536192265833423235934684093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139849300780404936875217223200565206777291561393102680961329167116179673420465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27969860156080987375043444640113041355458312278620536192265833423235934684093 + (144151184396719086317338902619285884992905944749891417048812467449802543239 : Int) * 5) * (139849300780404936875217223200565206777291561393102680961329167116179673420465 : Int) = (28690616078064582806630139153209470780422842002369993277509895760484947400288 : Int) * 5 * 27969860156080987375043444640113041355458312278620536192265833423235934684093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH3)) = N3.frac (28690616078064582806630139153209470780422842002369993277509895760484947400288) (139849300780404936875217223200565206777291561393102680961329167116179673420465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139849300780404936875217223200565206777291561393102680961329167116179673420465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139849300780404936875217223200565206777291561393102680961329167116179673420465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28690616078064582806630139153209470780422842002369993277509895760484947400288 : Int) * 139849300780404936875217223200565206777291561393102680961329167116179673420465 = (28690616078064582806630139153209470780422842002369993277509895760484947400288 : Int) * 139849300780404936875217223200565206777291561393102680961329167116179673420465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH3)) = q11EdgeS001G015082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 2 3 q11EdgeS001G015082P04LogH3 q11EdgeS001G015082P04LogH2 q11EdgeS001G015082P04LogH3_exact hBridge32
theorem q11EdgeS001G015082P04LogH1_exact : hsum (q11EdgeS001G015082P04LogY ^ 2) 1 5 = q11EdgeS001G015082P04LogH1 := by
  have hBridge1 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt2 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge6 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge8 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogH1 = N3.frac (163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443) (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P04LogH2 = N3.frac (28690616078064582806630139153209470780422842002369993277509895760484947400288) (139849300780404936875217223200565206777291561393102680961329167116179673420465) := rfl
  have hInt19 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139849300780404936875217223200565206777291561393102680961329167116179673420465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120370308792369668739001 : Int) * (28690616078064582806630139153209470780422842002369993277509895760484947400288 : Int) * (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) = (3453498316759959834019463825308519504661366823160913154009423074793642720459621616161802278144232288 : Int) * 3430196663175650180124601 * 139849300780404936875217223200565206777291561393102680961329167116179673420465 := rfl
  have hBridge23 : ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH2) = N3.frac (3453498316759959834019463825308519504661366823160913154009423074793642720459621616161802278144232288) (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 + (3453498316759959834019463825308519504661366823160913154009423074793642720459621616161802278144232288 : Int) * 3) * (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) = (163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443 : Int) * 3 * 479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH2)) = N3.frac (163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443) (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443 : Int) * 479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 = (163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443 : Int) * 479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH2)) = q11EdgeS001G015082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 1 4 q11EdgeS001G015082P04LogH2 q11EdgeS001G015082P04LogH1 q11EdgeS001G015082P04LogH2_exact hBridge32
theorem q11EdgeS001G015082P04LogH0_exact : hsum (q11EdgeS001G015082P04LogY ^ 2) 0 6 = q11EdgeS001G015082P04LogH0 := by
  have hBridge1 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt2 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge6 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge8 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P04LogH0 = N3.frac (1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908) (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P04LogH1 = N3.frac (163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443) (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465) := rfl
  have hInt19 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120370308792369668739001 : Int) * (163357033278224248210843929420063429616407664812781764970923350940450601876785773285756467751998685443 : Int) * (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) = (19663336539105260795060242858240292408916279416525906656647704767869230940103740028277533359404834107820246590101123465062443 : Int) * 3430196663175650180124601 * 479710604884392865130473396784264730335238893968862555450741783596970877468978455008783996421563359465 := rfl
  have hBridge23 : ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH1) = N3.frac (19663336539105260795060242858240292408916279416525906656647704767869230940103740028277533359404834107820246590101123465062443) (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 + (19663336539105260795060242858240292408916279416525906656647704767869230940103740028277533359404834107820246590101123465062443 : Int) * 1) * (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) = (1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908 : Int) * 1 * 1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH1)) = N3.frac (1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908) (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908 : Int) * 1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 = (1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908 : Int) * 1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P04LogY ^ 2) * q11EdgeS001G015082P04LogH1)) = q11EdgeS001G015082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 0 5 q11EdgeS001G015082P04LogH1 q11EdgeS001G015082P04LogH0 q11EdgeS001G015082P04LogH1_exact hBridge32
theorem q11EdgeS001G015082P04LogP0_exact : (q11EdgeS001G015082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P04LogP0 := by
  have hBridge1 : q11EdgeS001G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P04LogP1_exact : (q11EdgeS001G015082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P04LogP1 := by
  have hBridge1 : q11EdgeS001G015082P04LogP1 = N3.frac (120370308792369668739001) (3430196663175650180124601) := rfl
  have hBridge2 : q11EdgeS001G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt4 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge8 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge10 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120370308792369668739001 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1 * 3430196663175650180124601 := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogP0 * (q11EdgeS001G015082P04LogY ^ 2)) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120370308792369668739001 : Int) * 3430196663175650180124601 = (120370308792369668739001 : Int) * 3430196663175650180124601 := rfl
  have hBridge19 : (q11EdgeS001G015082P04LogP0 * (q11EdgeS001G015082P04LogY ^ 2)) = q11EdgeS001G015082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 0 q11EdgeS001G015082P04LogP0 q11EdgeS001G015082P04LogP1 q11EdgeS001G015082P04LogP0_exact hBridge19
theorem q11EdgeS001G015082P04LogP2_exact : (q11EdgeS001G015082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P04LogP2 := by
  have hBridge1 : q11EdgeS001G015082P04LogP2 = N3.frac (14489011238770426779792735902170178589458478001) (11766249148061364892468363534590730776171885409201) := rfl
  have hBridge2 : q11EdgeS001G015082P04LogP1 = N3.frac (120370308792369668739001) (3430196663175650180124601) := rfl
  have hBridge3 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt4 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge8 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge10 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge9.trans hBridge8
  have hInt11 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11766249148061364892468363534590730776171885409201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120370308792369668739001 : Int) * (120370308792369668739001 : Int) * (11766249148061364892468363534590730776171885409201 : Int) = (14489011238770426779792735902170178589458478001 : Int) * 3430196663175650180124601 * 3430196663175650180124601 := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogP1 * (q11EdgeS001G015082P04LogY ^ 2)) = N3.frac (14489011238770426779792735902170178589458478001) (11766249148061364892468363534590730776171885409201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11766249148061364892468363534590730776171885409201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11766249148061364892468363534590730776171885409201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14489011238770426779792735902170178589458478001 : Int) * 11766249148061364892468363534590730776171885409201 = (14489011238770426779792735902170178589458478001 : Int) * 11766249148061364892468363534590730776171885409201 := rfl
  have hBridge19 : (q11EdgeS001G015082P04LogP1 * (q11EdgeS001G015082P04LogY ^ 2)) = q11EdgeS001G015082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 1 q11EdgeS001G015082P04LogP1 q11EdgeS001G015082P04LogP2 q11EdgeS001G015082P04LogP1_exact hBridge19
theorem q11EdgeS001G015082P04LogP3_exact : (q11EdgeS001G015082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P04LogP3 := by
  have hBridge1 : q11EdgeS001G015082P04LogP3 = N3.frac (1744046756906910848395285386892145681535999063061180969226078369217001) (40360548565773430555618246233929352605278949896999330724770322400051853801) := rfl
  have hBridge2 : q11EdgeS001G015082P04LogP2 = N3.frac (14489011238770426779792735902170178589458478001) (11766249148061364892468363534590730776171885409201) := rfl
  have hBridge3 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt4 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge8 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge10 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge9.trans hBridge8
  have hInt11 : (11766249148061364892468363534590730776171885409201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40360548565773430555618246233929352605278949896999330724770322400051853801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14489011238770426779792735902170178589458478001 : Int) * (120370308792369668739001 : Int) * (40360548565773430555618246233929352605278949896999330724770322400051853801 : Int) = (1744046756906910848395285386892145681535999063061180969226078369217001 : Int) * 11766249148061364892468363534590730776171885409201 * 3430196663175650180124601 := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogP2 * (q11EdgeS001G015082P04LogY ^ 2)) = N3.frac (1744046756906910848395285386892145681535999063061180969226078369217001) (40360548565773430555618246233929352605278949896999330724770322400051853801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40360548565773430555618246233929352605278949896999330724770322400051853801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40360548565773430555618246233929352605278949896999330724770322400051853801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1744046756906910848395285386892145681535999063061180969226078369217001 : Int) * 40360548565773430555618246233929352605278949896999330724770322400051853801 = (1744046756906910848395285386892145681535999063061180969226078369217001 : Int) * 40360548565773430555618246233929352605278949896999330724770322400051853801 := rfl
  have hBridge19 : (q11EdgeS001G015082P04LogP2 * (q11EdgeS001G015082P04LogY ^ 2)) = q11EdgeS001G015082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 2 q11EdgeS001G015082P04LogP2 q11EdgeS001G015082P04LogP3 q11EdgeS001G015082P04LogP2_exact hBridge19
theorem q11EdgeS001G015082P04LogP4_exact : (q11EdgeS001G015082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P04LogP4 := by
  have hBridge1 : q11EdgeS001G015082P04LogP4 = N3.frac (209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001) (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401) := rfl
  have hBridge2 : q11EdgeS001G015082P04LogP3 = N3.frac (1744046756906910848395285386892145681535999063061180969226078369217001) (40360548565773430555618246233929352605278949896999330724770322400051853801) := rfl
  have hBridge3 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt4 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge8 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge10 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge9.trans hBridge8
  have hInt11 : (40360548565773430555618246233929352605278949896999330724770322400051853801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1744046756906910848395285386892145681535999063061180969226078369217001 : Int) * (120370308792369668739001 : Int) * (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 : Int) = (209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001 : Int) * 40360548565773430555618246233929352605278949896999330724770322400051853801 * 3430196663175650180124601 := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogP3 * (q11EdgeS001G015082P04LogY ^ 2)) = N3.frac (209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001) (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001 : Int) * 138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 = (209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001 : Int) * 138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 := rfl
  have hBridge19 : (q11EdgeS001G015082P04LogP3 * (q11EdgeS001G015082P04LogY ^ 2)) = q11EdgeS001G015082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 3 q11EdgeS001G015082P04LogP3 q11EdgeS001G015082P04LogP4 q11EdgeS001G015082P04LogP3_exact hBridge19
theorem q11EdgeS001G015082P04LogP5_exact : (q11EdgeS001G015082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P04LogP5 := by
  have hBridge1 : q11EdgeS001G015082P04LogP5 = N3.frac (25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001) (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001) := rfl
  have hBridge2 : q11EdgeS001G015082P04LogP4 = N3.frac (209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001) (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401) := rfl
  have hBridge3 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt4 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge8 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge10 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge9.trans hBridge8
  have hInt11 : (138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209931446677215737185539761017641377119303441993381634556365446809649861003805643255400956001 : Int) * (120370308792369668739001 : Int) * (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 : Int) = (25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001 : Int) * 138444619014254795131449753761692562867312812112225845728929807675893471131018313133848195215458401 * 3430196663175650180124601 := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogP4 * (q11EdgeS001G015082P04LogY ^ 2)) = N3.frac (25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001) (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001 : Int) * 474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 = (25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001 : Int) * 474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 := rfl
  have hBridge19 : (q11EdgeS001G015082P04LogP4 * (q11EdgeS001G015082P04LogY ^ 2)) = q11EdgeS001G015082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 4 q11EdgeS001G015082P04LogP4 q11EdgeS001G015082P04LogP5 q11EdgeS001G015082P04LogP4_exact hBridge19
theorem q11EdgeS001G015082P04LogP6_exact : (q11EdgeS001G015082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P04LogP6 := by
  have hBridge1 : q11EdgeS001G015082P04LogP6 = N3.frac (3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001) (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601) := rfl
  have hBridge2 : q11EdgeS001G015082P04LogP5 = N3.frac (25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001) (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001) := rfl
  have hBridge3 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hInt4 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge8 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge10 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge9.trans hBridge8
  have hInt11 : (474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25269513061765345728995160043930387831593617121086741369188579100310808835207815568400416951816687192779539553695001 : Int) * (120370308792369668739001 : Int) * (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 : Int) = (3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001 : Int) * 474892270177320969958783207010026961016744866425268544111376522556015774746412306334827324258290785542576888890203512223001 * 3430196663175650180124601 := rfl
  have hBridge15 : (q11EdgeS001G015082P04LogP5 * (q11EdgeS001G015082P04LogY ^ 2)) = N3.frac (3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001) (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001 : Int) * 1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 = (3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001 : Int) * 1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 := rfl
  have hBridge19 : (q11EdgeS001G015082P04LogP5 * (q11EdgeS001G015082P04LogY ^ 2)) = q11EdgeS001G015082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04LogY ^ 2) 5 q11EdgeS001G015082P04LogP5 q11EdgeS001G015082P04LogP6 q11EdgeS001G015082P04LogP5_exact hBridge19
def q11EdgeS001G015082P04LogPositive : QI := ⟨((1107387994157 : Rat) / 1099511627776), ((553693997877 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P04LogPositive_exact : logPos q11EdgeS001G015082P04LogArgument q11EdgeS001G015082P04LogK = q11EdgeS001G015082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P04LogArgument q11EdgeS001G015082P04LogK q11EdgeS001G015082P04LogDown q11EdgeS001G015082P04LogUp q11EdgeS001G015082P04LogY q11EdgeS001G015082P04LogH0 q11EdgeS001G015082P04LogP6 q11EdgeS001G015082P04LogPositive
    q11EdgeS001G015082P04LogDown_exact q11EdgeS001G015082P04LogUp_exact q11EdgeS001G015082P04LogY_exact q11EdgeS001G015082P04LogH0_exact q11EdgeS001G015082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P04LogDown = N3.frac (752567383275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P04LogUp = N3.frac (188141845819) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G015082P04LogY = N3.frac (-346944244501) (1852079011051) := rfl
  have hBridge7 : q11EdgeS001G015082P04LogH0 = N3.frac (1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908) (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465) := rfl
  have hBridge8 : q11EdgeS001G015082P04LogP6 = N3.frac (3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001) (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752567383275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752567383274 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852079011051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852079011050 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346944244501 : Int) * 1 < (0 : Int) * 1852079011051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346944244500 rfl
  have hBridge16 : q11EdgeS001G015082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082P04LogY) = N3.frac (346944244501) (1852079011051) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346944244501) (1852079011051))
  have hInt18 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346944244501 : Int) * (1665165052703522421702244055147983712331937241580081412002567355424463890436422381478454211914382406012849166594656293317760908 : Int) * (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 : Int) = (-577719431179691434138998990089635788828457283213747268977304044600106168640419802315369511961956756750134593802650514588895612951011766908 : Int) * 1852079011051 * 1645501716164417160907183812289743419923020962163555505345919650656594659496318641450176678554977571905028920004555169852698465 := rfl
  have hBridge22 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0) = N3.frac (-577719431179691434138998990089635788828457283213747268977304044600106168640419802315369511961956756750134593802650514588895612951011766908) (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-577719431179691434138998990089635788828457283213747268977304044600106168640419802315369511961956756750134593802650514588895612951011766908 : Int) * (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 : Int) = (-1155438862359382868277997980179271577656914566427494537954608089200212337280839604630739023923913513500269187605301029177791225902023533816 : Int) * 1 * 3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) = N3.frac (-1155438862359382868277997980179271577656914566427494537954608089200212337280839604630739023923913513500269187605301029177791225902023533816) (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3016988333680200633608856667003883010342462369013813173364065184036229902417230924265358710886001063732347330311012742784956656057623048074993508968622688138651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346944244501 : Int) * (3041699090277513383072497856343959510537514912554959200415702680392817764899829441249424828784676380970565507788509213935756625349827434001 : Int) * (3016988333680200633608856667003883010342462369013813173364065184036229902417230924265358710886001063732347330311012742784956656057623048074993508968622688138651 : Int) = (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501 : Int) * 1852079011051 * 1628973880530155722228968516273631922289792171818437487061033851431145653210063021415907345863113282208308851094900179385012612136873573616678147601 := rfl
  have hBridge32 : ((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) = N3.frac (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501) (3016988333680200633608856667003883010342462369013813173364065184036229902417230924265358710886001063732347330311012742784956656057623048074993508968622688138651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852079011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346944244501 : Int) * (-346944244501 : Int) * (3430196663175650180124601 : Int) = (120370308792369668739001 : Int) * 1852079011051 * 1852079011051 := rfl
  have hBridge37 : (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) = N3.frac (120370308792369668739001) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082P04LogY ^ 2) = (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogY) := pow_two q11EdgeS001G015082P04LogY
  have hBridge39 : (q11EdgeS001G015082P04LogY ^ 2) = N3.frac (120370308792369668739001) (3430196663175650180124601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3430196663175650180124601 - (120370308792369668739001 : Int) * 1) * (3430196663175650180124601 : Int) = (3309826354383280511385600 : Int) * 1 * 3430196663175650180124601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2)) = N3.frac (3309826354383280511385600) (3430196663175650180124601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3016988333680200633608856667003883010342462369013813173364065184036229902417230924265358710886001063732347330311012742784956656057623048074993508968622688138651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3430196663175650180124601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2911118072290623146332878128704029239462229607401583522794955678597602873851851982413305144963461749233334987205341527890880019039016223181947807280446151065600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3309826354383280511385600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501 : Int) * 3430196663175650180124601 * (2911118072290623146332878128704029239462229607401583522794955678597602873851851982413305144963461749233334987205341527890880019039016223181947807280446151065600 : Int) = (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501 : Int) * 3016988333680200633608856667003883010342462369013813173364065184036229902417230924265358710886001063732347330311012742784956656057623048074993508968622688138651 * (3309826354383280511385600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))) = N3.frac (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501) (2911118072290623146332878128704029239462229607401583522794955678597602873851851982413305144963461749233334987205341527890880019039016223181947807280446151065600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2911118072290623146332878128704029239462229607401583522794955678597602873851851982413305144963461749233334987205341527890880019039016223181947807280446151065600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501 : Int) * (1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 : Int) = (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501 : Int) * 1 * 2911118072290623146332878128704029239462229607401583522794955678597602873851851982413305144963461749233334987205341527890880019039016223181947807280446151065600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2)))) = N3.frac (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501) (1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G015082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G015082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G015082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188141845819 : Int) * 1099511627776 - (752567383275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G015082P04LogUp - q11EdgeS001G015082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752567383275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752567383275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752567383275 : Int) = (1 : Int) * 1099511627776 * (752567383275 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082P04LogUp - q11EdgeS001G015082P04LogDown) / q11EdgeS001G015082P04LogDown) = N3.frac (1) (752567383275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1155438862359382868277997980179271577656914566427494537954608089200212337280839604630739023923913513500269187605301029177791225902023533816 : Int) * 1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 - (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501 : Int) * 3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715) * (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) = (-127476733494298339509040161148494593078661804920652251935313220506384542789574012248819474269087091380550964156353807448273405163434889047392983470461040014582051 : Int) * 3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 * 1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) = N3.frac (-127476733494298339509040161148494593078661804920652251935313220506384542789574012248819474269087091380550964156353807448273405163434889047392983470461040014582051) (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-127476733494298339509040161148494593078661804920652251935313220506384542789574012248819474269087091380550964156353807448273405163434889047392983470461040014582051 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800) * (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 : Int) = (6459097960079520422156889511432588335426972028450466479955105610174021515031190762274780272799545264685979618526458034704851311997220665682656158048778952693216858352929703849 : Int) * 336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) + ((q11EdgeS001G015082P04LogK : Rat) * L2.lo)) = N3.frac (6459097960079520422156889511432588335426972028450466479955105610174021515031190762274780272799545264685979618526458034704851311997220665682656158048778952693216858352929703849) (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1155438862359382868277997980179271577656914566427494537954608089200212337280839604630739023923913513500269187605301029177791225902023533816 : Int) * 1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 + (1055299992875710875119004370880197062378371859754401399429105011585926825349742761438038662723490825001611703218413760518018463131801183920200384678501 : Int) * 3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715) * (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) = (-127476733006749742800461736843514573732010762101844452728779773970138027436875818937238318484713229202298203005609200561366247804110359080500836499328462293114589 : Int) * 3047599191156517036288790133067064013041563274152220369655017410246173239771309915232219079307326781107351204255591129395955102400905736715 * 1455559036145311573166439064352014619731114803700791761397477839298801436925925991206652572481730874616667493602670763945440009519508111590973903640223075532800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) = N3.frac (-127476733006749742800461736843514573732010762101844452728779773970138027436875818937238318484713229202298203005609200561366247804110359080500836499328462293114589) (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752567383275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-127476733006749742800461736843514573732010762101844452728779773970138027436875818937238318484713229202298203005609200561366247804110359080500836499328462293114589 : Int) * 752567383275 + (1 : Int) * 336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800) * (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) = (-127476733006302960034131427106106498678513400075664116711672199574798820419768433614606872550462463098707557284588066939180810622639525368731365481686829474848477 : Int) * 336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 * 752567383275 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) + ((q11EdgeS001G015082P04LogUp - q11EdgeS001G015082P04LogDown) / q11EdgeS001G015082P04LogDown)) = N3.frac (-127476733006302960034131427106106498678513400075664116711672199574798820419768433614606872550462463098707557284588066939180810622639525368731365481686829474848477) (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-127476733006302960034131427106106498678513400075664116711672199574798820419768433614606872550462463098707557284588066939180810622639525368731365481686829474848477 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800) * (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 : Int) = (6459097969387293620772558806115801156375597587164737376446285953246826693932314064657605132084602448710425731354756606733306949411004646464295472188568978161825789770047453271 : Int) * 336234137349566973401447423865315377157887519654882896882817380878023131929888903968736744243279832036450191022216946471396642199006373777514971740891530448076800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) + ((q11EdgeS001G015082P04LogUp - q11EdgeS001G015082P04LogDown) / q11EdgeS001G015082P04LogDown)) + ((q11EdgeS001G015082P04LogK : Rat) * L2.hi)) = N3.frac (6459097969387293620772558806115801156375597587164737376446285953246826693932314064657605132084602448710425731354756606733306949411004646464295472188568978161825789770047453271) (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107387994157 : Int) * 6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 ≤ (6459097960079520422156889511432588335426972028450466479955105610174021515031190762274780272799545264685979618526458034704851311997220665682656158048778952693216858352929703849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4742211649529440407472029848751845143204275586515060350212641818166519424964138275337129761474510784178072681568788045594375033440451567686649233031100329394560977515602509824 rfl
  have hInt115 : (6459097960079520422156889511432588335426972028450466479955105610174021515031190762274780272799545264685979618526458034704851311997220665682656158048778952693216858352929703849 : Int) * 1099511627776 < ((1107387994157 : Int)+1) * 6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1670945572256428683589513117429249544408019939128915801879669676241575590178090880560711582277011891077706413551011501055493782916328938018516091006290006605439022484397490175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) + ((q11EdgeS001G015082P04LogK : Rat) * L2.lo))) = N3.frac (1107387994157) 1099511627776 := root129_rdn_cert (1107387994157 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107387995754 : Int)-1) * 6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 < (6459097969387293620772558806115801156375597587164737376446285953246826693932314064657605132084602448710425731354756606733306949411004646464295472188568978161825789770047453271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3348146259023067090090606846380844245826071740769627450437644674943848415790826000013717134005849168592954997912351676637015696872107565799536183194827446201644074760505655295 rfl
  have hInt119 : (6459097969387293620772558806115801156375597587164737376446285953246826693932314064657605132084602448710425731354756606733306949411004646464295472188568978161825789770047453271 : Int) * 1099511627776 ≤ (1107387995754 : Int) * 6413157221785869091061542966181094687612295525643976152092311494408095015142229155897841343751522675255779095119799546649868816356780505705165324037390336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3065010962762802000970936119800250441786223784874348701654666819464246599351403155884124209745673506662824097207447870012853119484672939905629140842562889798355925239494344704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) + ((q11EdgeS001G015082P04LogUp - q11EdgeS001G015082P04LogDown) / q11EdgeS001G015082P04LogDown)) + ((q11EdgeS001G015082P04LogK : Rat) * L2.hi))) = N3.frac (1107387995754) 1099511627776 := root129_rup_cert (1107387995754 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082P04LogPositive.lo = N3.frac (1107387994157) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G015082P04LogPositive.hi = N3.frac (553693997877) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107387994157 : Int) * 1099511627776 = (1107387994157 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) + ((q11EdgeS001G015082P04LogK : Rat) * L2.lo))) = q11EdgeS001G015082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107387995754 : Int) * 549755813888 = (553693997877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082P04LogY * q11EdgeS001G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P04LogY) * q11EdgeS001G015082P04LogP6) / ((1 : Rat) - (q11EdgeS001G015082P04LogY ^ 2))))) + ((q11EdgeS001G015082P04LogUp - q11EdgeS001G015082P04LogDown) / q11EdgeS001G015082P04LogDown)) + ((q11EdgeS001G015082P04LogK : Rat) * L2.hi))) = q11EdgeS001G015082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082P04LogValue : QI := ⟨((1107387994157 : Rat) / 1099511627776), ((553693997877 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P04LogValue_exact : logI q11EdgeS001G015082P04LogArgument = q11EdgeS001G015082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P04LogArgument q11EdgeS001G015082P04LogK q11EdgeS001G015082P04LogPositive q11EdgeS001G015082P04LogValue q11EdgeS001G015082P04LogK_exact q11EdgeS001G015082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P04LogArgument = N3.frac (68694181248038964663728471729958064171719481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (68694181248038964663728471729958064171719481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68694181248038964663728471729958064171719480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P04LogPositive.lo = N3.frac (1107387994157) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082P04LogPositive.hi = N3.frac (553693997877) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G015082P04LogValue.lo = N3.frac (1107387994157) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082P04LogValue.hi = N3.frac (553693997877) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1107387994157 : Int) * 1099511627776 = (1107387994157 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082P04LogPositive.lo = q11EdgeS001G015082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (553693997877 : Int) * 549755813888 = (553693997877 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G015082P04LogPositive.hi = q11EdgeS001G015082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P04AtanMagnitude : Rat := ((8273834182168400731691 : Rat) / 487697830650000000000)
def q11EdgeS001G015082P04AtanReduced : Rat := ((487697830650000000000 : Rat) / 8273834182168400731691)
def q11EdgeS001G015082P04AtanRatio : Rat := ((487697830650000000000 : Rat) / 8273834182168400731691)
def q11EdgeS001G015082P04AtanDown : Rat := ((32405135505 : Rat) / 549755813888)
def q11EdgeS001G015082P04AtanUp : Rat := ((64810271011 : Rat) / 1099511627776)
def q11EdgeS001G015082P04AtanIndex : Nat := 0
theorem q11EdgeS001G015082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P04AtanArgument = q11EdgeS001G015082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P04AtanArgument = N3.frac (8273834182168400731691) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (8273834182168400731691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8273834182168400731691 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P04AtanMagnitude = N3.frac (8273834182168400731691) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8273834182168400731691 : Int) * 487697830650000000000 = (8273834182168400731691 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082P04AtanArgument = q11EdgeS001G015082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P04AtanMagnitude = q11EdgeS001G015082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P04AtanMagnitude = N3.frac (8273834182168400731691) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (8273834182168400731691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7786136351518400731690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (8273834182168400731691 : Int) = (487697830650000000000 : Int) * 1 * (8273834182168400731691 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P04AtanMagnitude) = N3.frac (487697830650000000000) (8273834182168400731691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P04AtanReduced = N3.frac (487697830650000000000) (8273834182168400731691) := rfl
  have hInt14 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 8273834182168400731691 = (487697830650000000000 : Int) * 8273834182168400731691 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P04AtanMagnitude) = q11EdgeS001G015082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P04AtanIndex_exact : atIdx q11EdgeS001G015082P04AtanReduced = q11EdgeS001G015082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P04AtanReduced = N3.frac (487697830650000000000) (8273834182168400731691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8273834182168400731691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8273834182168400731690 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (487697830650000000000 : Int) * 8 < (1 : Int) * 8273834182168400731691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4372251536968400731690 rfl
  have hBridge13 : q11EdgeS001G015082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P04AtanIndex]
theorem q11EdgeS001G015082P04AtanRatio_exact : (q11EdgeS001G015082P04AtanReduced - (q11EdgeS001G015082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P04AtanReduced * ((q11EdgeS001G015082P04AtanIndex : Rat) / 4)) = q11EdgeS001G015082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P04AtanReduced = N3.frac (487697830650000000000) (8273834182168400731691) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 1 - (0 : Int) * 8273834182168400731691) * (8273834182168400731691 : Int) = (487697830650000000000 : Int) * 8273834182168400731691 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P04AtanReduced - ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (487697830650000000000) (8273834182168400731691) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8273834182168400731691 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P04AtanReduced * ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P04AtanReduced * ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (487697830650000000000 : Int) * 1 * (8273834182168400731691 : Int) = (487697830650000000000 : Int) * 8273834182168400731691 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P04AtanReduced - ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P04AtanReduced * ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (487697830650000000000) (8273834182168400731691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P04AtanRatio = N3.frac (487697830650000000000) (8273834182168400731691) := rfl
  have hInt35 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8273834182168400731691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (487697830650000000000 : Int) * 8273834182168400731691 = (487697830650000000000 : Int) * 8273834182168400731691 := rfl
  have hBridge38 : ((q11EdgeS001G015082P04AtanReduced - ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P04AtanReduced * ((q11EdgeS001G015082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P04AtanDown_exact : rdn q11EdgeS001G015082P04AtanRatio = q11EdgeS001G015082P04AtanDown := by
  have hBridge1 : q11EdgeS001G015082P04AtanRatio = N3.frac (487697830650000000000) (8273834182168400731691) := rfl
  have hInt2 : 0 < (8273834182168400731691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64810271010 : Int) * 8273834182168400731691 ≤ (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2669723255223994422090 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 < ((64810271010 : Int)+1) * 8273834182168400731691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5604110926944406309600 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P04AtanRatio) = N3.frac (64810271010) 1099511627776 := root129_rdn_cert (64810271010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64810271010 : Int) * 549755813888 = (32405135505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P04AtanRatio) = q11EdgeS001G015082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P04AtanUp_exact : rup q11EdgeS001G015082P04AtanRatio = q11EdgeS001G015082P04AtanUp := by
  have hBridge1 : q11EdgeS001G015082P04AtanRatio = N3.frac (487697830650000000000) (8273834182168400731691) := rfl
  have hInt2 : 0 < (8273834182168400731691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64810271011 : Int)-1) * 8273834182168400731691 < (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2669723255223994422089 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 ≤ (64810271011 : Int) * 8273834182168400731691 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5604110926944406309601 rfl
  have hBridge5 : (rup q11EdgeS001G015082P04AtanRatio) = N3.frac (64810271011) 1099511627776 := root129_rup_cert (64810271011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P04AtanUp = N3.frac (64810271011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64810271011 : Int) * 1099511627776 = (64810271011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P04AtanRatio) = q11EdgeS001G015082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P04AtanH0 : Rat := ((193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G015082P04AtanH1 : Rat := ((641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G015082P04AtanH2 : Rat := ((2120476517067812356149738590155600411152366877190023677096107103770799293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G015082P04AtanH3 : Rat := ((1002074808649407652372943578511265772957901756871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G015082P04AtanH4 : Rat := ((3315095168676353525996759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G015082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P04AtanP1 : Rat := ((1050092807097411605025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G015082P04AtanP2 : Rat := ((1102694903517721700519644131143546605250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G015082P04AtanP3 : Rat := ((1157931986606933835148035253692493885999464208242728473634390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G015082P04AtanP4 : Rat := ((1215936050243957569939043828760656892116984258159846465032527758542728760819062890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G015082P04AtanP5 : Rat := ((1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G015082P04AtanP6 : Rat := ((1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G015082P04AtanH6_exact : hsum (-q11EdgeS001G015082P04AtanDown ^ 2) 6 0 = q11EdgeS001G015082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge8 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (-1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P04AtanH5_exact : hsum (-q11EdgeS001G015082P04AtanDown ^ 2) 5 1 = q11EdgeS001G015082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge8 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (-1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1050092807097411605025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH6)) = q11EdgeS001G015082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P04AtanDown ^ 2) 5 0 q11EdgeS001G015082P04AtanH6 q11EdgeS001G015082P04AtanH5 q11EdgeS001G015082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_935220fecdc29747 : q11EdgeS001G015082P04AtanH4 = N3.frac (3315095168676353525996759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanH4_exact : hsum (-q11EdgeS001G015082P04AtanDown ^ 2) 4 2 = q11EdgeS001G015082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge8 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (-1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P04AtanH4 = N3.frac (3315095168676353525996759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_935220fecdc29747
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1050092807097411605025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1050092807097411605025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH5) = N3.frac (-1050092807097411605025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1050092807097411605025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315095168676353525996759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH5)) = N3.frac (3315095168676353525996759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315095168676353525996759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315095168676353525996759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH5)) = q11EdgeS001G015082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P04AtanDown ^ 2) 4 1 q11EdgeS001G015082P04AtanH5 q11EdgeS001G015082P04AtanH4 q11EdgeS001G015082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0b5de2f9cdf7ff1 : q11EdgeS001G015082P04AtanH3 = N3.frac (1002074808649407652372943578511265772957901756871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanH3_exact : hsum (-q11EdgeS001G015082P04AtanDown ^ 2) 3 3 = q11EdgeS001G015082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge8 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (-1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P04AtanH3 = N3.frac (1002074808649407652372943578511265772957901756871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0b5de2f9cdf7ff1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P04AtanH4 = N3.frac (3315095168676353525996759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_935220fecdc29747
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1050092807097411605025 : Int) * (3315095168676353525996759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-386795287941157698869963425882686150793123775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH4) = N3.frac (-386795287941157698869963425882686150793123775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-386795287941157698869963425882686150793123775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002074808649407652372943578511265772957901756871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH4)) = N3.frac (1002074808649407652372943578511265772957901756871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002074808649407652372943578511265772957901756871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002074808649407652372943578511265772957901756871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH4)) = q11EdgeS001G015082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P04AtanDown ^ 2) 3 2 q11EdgeS001G015082P04AtanH4 q11EdgeS001G015082P04AtanH3 q11EdgeS001G015082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f097bbdb6aa7e624 : q11EdgeS001G015082P04AtanH2 = N3.frac (2120476517067812356149738590155600411152366877190023677096107103770799293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanH2_exact : hsum (-q11EdgeS001G015082P04AtanDown ^ 2) 2 4 = q11EdgeS001G015082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge8 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (-1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P04AtanH2 = N3.frac (2120476517067812356149738590155600411152366877190023677096107103770799293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f097bbdb6aa7e624
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P04AtanH3 = N3.frac (1002074808649407652372943578511265772957901756871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0b5de2f9cdf7ff1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1050092807097411605025 : Int) * (1002074808649407652372943578511265772957901756871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1052271548736258076033243085144685640514937247691076378790071431876775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH3) = N3.frac (-1052271548736258076033243085144685640514937247691076378790071431876775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1052271548736258076033243085144685640514937247691076378790071431876775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120476517067812356149738590155600411152366877190023677096107103770799293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH3)) = N3.frac (2120476517067812356149738590155600411152366877190023677096107103770799293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120476517067812356149738590155600411152366877190023677096107103770799293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120476517067812356149738590155600411152366877190023677096107103770799293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH3)) = q11EdgeS001G015082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P04AtanDown ^ 2) 2 3 q11EdgeS001G015082P04AtanH3 q11EdgeS001G015082P04AtanH2 q11EdgeS001G015082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2103398bd7f9086 : q11EdgeS001G015082P04AtanH1 = N3.frac (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanH1_exact : hsum (-q11EdgeS001G015082P04AtanDown ^ 2) 1 5 = q11EdgeS001G015082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge8 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (-1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P04AtanH1 = N3.frac (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d2103398bd7f9086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P04AtanH2 = N3.frac (2120476517067812356149738590155600411152366877190023677096107103770799293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f097bbdb6aa7e624
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1050092807097411605025 : Int) * (2120476517067812356149738590155600411152366877190023677096107103770799293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-445339427638376301472792023366157993563716147861039640562607997135000607675520647971653049465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH2) = N3.frac (-445339427638376301472792023366157993563716147861039640562607997135000607675520647971653049465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-445339427638376301472792023366157993563716147861039640562607997135000607675520647971653049465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH2)) = N3.frac (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH2)) = q11EdgeS001G015082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P04AtanDown ^ 2) 1 4 q11EdgeS001G015082P04AtanH2 q11EdgeS001G015082P04AtanH1 q11EdgeS001G015082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e5730c6c8d37c2a : q11EdgeS001G015082P04AtanH0 = N3.frac (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanH0_exact : hsum (-q11EdgeS001G015082P04AtanDown ^ 2) 0 6 = q11EdgeS001G015082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge8 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (-1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P04AtanH0 = N3.frac (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2e5730c6c8d37c2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P04AtanH1 = N3.frac (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d2103398bd7f9086
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1050092807097411605025 : Int) * (641128832365171106815959246488712122989653571171503847038945784611372025071931728492679106062997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-224414925096476121726720987322211638176863197984885369661654825522132952164003620171626897395212544748819248843919975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH1) = N3.frac (-224414925096476121726720987322211638176863197984885369661654825522132952164003620171626897395212544748819248843919975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-224414925096476121726720987322211638176863197984885369661654825522132952164003620171626897395212544748819248843919975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH1)) = N3.frac (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P04AtanDown ^ 2)) * q11EdgeS001G015082P04AtanH1)) = q11EdgeS001G015082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P04AtanDown ^ 2) 0 5 q11EdgeS001G015082P04AtanH1 q11EdgeS001G015082P04AtanH0 q11EdgeS001G015082P04AtanH1_exact hBridge33
theorem q11EdgeS001G015082P04AtanP0_exact : (q11EdgeS001G015082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce93af10aa2e9269 : q11EdgeS001G015082P04AtanP1 = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanP1_exact : (q11EdgeS001G015082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P04AtanP1 = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce93af10aa2e9269
  have hBridge2 : q11EdgeS001G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge10 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1050092807097411605025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04AtanP0 * (q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050092807097411605025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1050092807097411605025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P04AtanP0 * (q11EdgeS001G015082P04AtanDown ^ 2)) = q11EdgeS001G015082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04AtanDown ^ 2) 0 q11EdgeS001G015082P04AtanP0 q11EdgeS001G015082P04AtanP1 q11EdgeS001G015082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e28f00bdd27dfcf6 : q11EdgeS001G015082P04AtanP2 = N3.frac (1102694903517721700519644131143546605250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanP2_exact : (q11EdgeS001G015082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P04AtanP2 = N3.frac (1102694903517721700519644131143546605250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e28f00bdd27dfcf6
  have hBridge2 : q11EdgeS001G015082P04AtanP1 = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce93af10aa2e9269
  have hBridge3 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge10 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050092807097411605025 : Int) * (1050092807097411605025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1102694903517721700519644131143546605250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04AtanP1 * (q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (1102694903517721700519644131143546605250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102694903517721700519644131143546605250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1102694903517721700519644131143546605250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P04AtanP1 * (q11EdgeS001G015082P04AtanDown ^ 2)) = q11EdgeS001G015082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04AtanDown ^ 2) 1 q11EdgeS001G015082P04AtanP1 q11EdgeS001G015082P04AtanP2 q11EdgeS001G015082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef04fa94a8613eb6 : q11EdgeS001G015082P04AtanP3 = N3.frac (1157931986606933835148035253692493885999464208242728473634390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanP3_exact : (q11EdgeS001G015082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P04AtanP3 = N3.frac (1157931986606933835148035253692493885999464208242728473634390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef04fa94a8613eb6
  have hBridge2 : q11EdgeS001G015082P04AtanP2 = N3.frac (1102694903517721700519644131143546605250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e28f00bdd27dfcf6
  have hBridge3 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge10 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1102694903517721700519644131143546605250625 : Int) * (1050092807097411605025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1157931986606933835148035253692493885999464208242728473634390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04AtanP2 * (q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (1157931986606933835148035253692493885999464208242728473634390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1157931986606933835148035253692493885999464208242728473634390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1157931986606933835148035253692493885999464208242728473634390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P04AtanP2 * (q11EdgeS001G015082P04AtanDown ^ 2)) = q11EdgeS001G015082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04AtanDown ^ 2) 2 q11EdgeS001G015082P04AtanP2 q11EdgeS001G015082P04AtanP3 q11EdgeS001G015082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dcf4daf062d698b5 : q11EdgeS001G015082P04AtanP4 = N3.frac (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanP4_exact : (q11EdgeS001G015082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P04AtanP4 = N3.frac (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcf4daf062d698b5
  have hBridge2 : q11EdgeS001G015082P04AtanP3 = N3.frac (1157931986606933835148035253692493885999464208242728473634390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef04fa94a8613eb6
  have hBridge3 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge10 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1157931986606933835148035253692493885999464208242728473634390625 : Int) * (1050092807097411605025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04AtanP3 * (q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P04AtanP3 * (q11EdgeS001G015082P04AtanDown ^ 2)) = q11EdgeS001G015082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04AtanDown ^ 2) 3 q11EdgeS001G015082P04AtanP3 q11EdgeS001G015082P04AtanP4 q11EdgeS001G015082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e5b9fed0f2badad6 : q11EdgeS001G015082P04AtanP5 = N3.frac (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanP5_exact : (q11EdgeS001G015082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P04AtanP5 = N3.frac (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5b9fed0f2badad6
  have hBridge2 : q11EdgeS001G015082P04AtanP4 = N3.frac (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcf4daf062d698b5
  have hBridge3 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge10 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1215936050243957569939043828760656892116984258159846465032527758542728760819062890625 : Int) * (1050092807097411605025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04AtanP4 * (q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P04AtanP4 * (q11EdgeS001G015082P04AtanDown ^ 2)) = q11EdgeS001G015082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04AtanDown ^ 2) 4 q11EdgeS001G015082P04AtanP4 q11EdgeS001G015082P04AtanP5 q11EdgeS001G015082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_095503537b376122 : q11EdgeS001G015082P04AtanP6 = N3.frac (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanP6_exact : (q11EdgeS001G015082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P04AtanP6 = N3.frac (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_095503537b376122
  have hBridge2 : q11EdgeS001G015082P04AtanP5 = N3.frac (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5b9fed0f2badad6
  have hBridge3 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32405135505 : Int) * (32405135505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1050092807097411605025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P04AtanDown ^ 2) = (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanDown) := pow_two q11EdgeS001G015082P04AtanDown
  have hBridge10 : (q11EdgeS001G015082P04AtanDown ^ 2) = N3.frac (1050092807097411605025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1276845700251616721668212302735066477780417016460329535805044017439943341680634233560554484167197275390625 : Int) * (1050092807097411605025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P04AtanP5 * (q11EdgeS001G015082P04AtanDown ^ 2)) = N3.frac (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P04AtanP5 * (q11EdgeS001G015082P04AtanDown ^ 2)) = q11EdgeS001G015082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P04AtanDown ^ 2) 5 q11EdgeS001G015082P04AtanP5 q11EdgeS001G015082P04AtanP6 q11EdgeS001G015082P04AtanP5_exact hBridge19
def q11EdgeS001G015082P04AtanSeries : QI := ⟨((24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Rat) / (1001 * 2 ^ 507)), ((24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G015082P04AtanShifted : QI := ⟨((24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Rat) / (1001 * 2 ^ 507)), ((24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G015082P04AtanPositive : QI := ⟨((60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G015082P04AtanValue : QI := ⟨((1662373459431 : Rat) / 1099511627776), ((1662373459433 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c6fe4079345f9c19 : q11EdgeS001G015082P04AtanSeries.lo = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_696d5a04ce01c3c6 : q11EdgeS001G015082P04AtanSeries.hi = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanSeries_exact : atser q11EdgeS001G015082P04AtanRatio = q11EdgeS001G015082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P04AtanRatio q11EdgeS001G015082P04AtanDown q11EdgeS001G015082P04AtanUp q11EdgeS001G015082P04AtanH0 q11EdgeS001G015082P04AtanP6 q11EdgeS001G015082P04AtanSeries
    q11EdgeS001G015082P04AtanDown_exact q11EdgeS001G015082P04AtanUp_exact q11EdgeS001G015082P04AtanH0_exact q11EdgeS001G015082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P04AtanDown = N3.frac (32405135505) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082P04AtanUp = N3.frac (64810271011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P04AtanH0 = N3.frac (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2e5730c6c8d37c2a
  have hBridge7 : q11EdgeS001G015082P04AtanP6 = N3.frac (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_095503537b376122
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (32405135505 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32405135505 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (32405135505 : Int) * (193948671610735517436384388626185517193256091926868835809987535070600783937774250272877877206677651733146243487388069273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (6284932984560631055242326330698122475915970931056921174784242506323758145262802068192390837199140195267802120190534143311891837865 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanH0) = N3.frac (6284932984560631055242326330698122475915970931056921174784242506323758145262802068192390837199140195267802120190534143311891837865) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32405135505 : Int) * (1340806485607480398575490810859828990915915257396056567485748221355249600815976272318068824406663577069381064785982715087890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (43449015852093234557470188697795084011757647977016166522020848269329598057538869673331800714813984439881304190870953707010903687744140625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanP6) = N3.frac (43449015852093234557470188697795084011757647977016166522020848269329598057538869673331800714813984439881304190870953707010903687744140625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (43449015852093234557470188697795084011757647977016166522020848269329598057538869673331800714813984439881304190870953707010903687744140625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (43449015852093234557470188697795084011757647977016166522020848269329598057538869673331800714813984439881304190870953707010903687744140625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanP6) / (13 : Rat)) = N3.frac (43449015852093234557470188697795084011757647977016166522020848269329598057538869673331800714813984439881304190870953707010903687744140625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((6284932984560631055242326330698122475915970931056921174784242506323758145262802068192390837199140195267802120190534143311891837865 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (43449015852093234557470188697795084011757647977016166522020848269329598057538869673331800714813984439881304190870953707010903687744140625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanH0) - ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanP6) / (13 : Rat))) = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((6284932984560631055242326330698122475915970931056921174784242506323758145262802068192390837199140195267802120190534143311891837865 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (43449015852093234557470188697795084011757647977016166522020848269329598057538869673331800714813984439881304190870953707010903687744140625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24693557718644683233323531144842801427333643686296029741610342485829126823150687175102371653672407524840778610368115973425671885525439650836441519318829405 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanH0) + ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanP6) / (13 : Rat))) = N3.frac (24693557718644683233323531144842801427333643686296029741610342485829126823150687175102371653672407524840778610368115973425671885525439650836441519318829405) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64810271011 : Int) * 549755813888 - (32405135505 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G015082P04AtanUp - q11EdgeS001G015082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((24693557718644683233323531144842801427333643686296029741610342485829126823150687175102371653672407524840778610368115973425671885525439650836441519318829405 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanH0) + ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P04AtanUp - q11EdgeS001G015082P04AtanDown)) = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P04AtanSeries.lo = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6fe4079345f9c19
  have hBridge52 : q11EdgeS001G015082P04AtanSeries.hi = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_696d5a04ce01c3c6
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanH0) - ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanP6) / (13 : Rat))) = q11EdgeS001G015082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanH0) + ((q11EdgeS001G015082P04AtanDown * q11EdgeS001G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P04AtanUp - q11EdgeS001G015082P04AtanDown)) = q11EdgeS001G015082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_338bce39c0e77f1c : q11EdgeS001G015082P04AtanShifted.lo = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28fb3cf5b42ce000 : q11EdgeS001G015082P04AtanShifted.hi = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanShifted_exact : atanS q11EdgeS001G015082P04AtanReduced = q11EdgeS001G015082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P04AtanReduced q11EdgeS001G015082P04AtanRatio q11EdgeS001G015082P04AtanIndex q11EdgeS001G015082P04AtanSeries q11EdgeS001G015082P04AtanShifted
    q11EdgeS001G015082P04AtanIndex_exact q11EdgeS001G015082P04AtanRatio_exact q11EdgeS001G015082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P04AtanSeries.lo = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6fe4079345f9c19
  have hBridge5 : q11EdgeS001G015082P04AtanSeries.hi = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_696d5a04ce01c3c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P04AtanSeries.lo) = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P04AtanSeries.hi) = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P04AtanShifted.lo = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_338bce39c0e77f1c
  have hBridge17 : q11EdgeS001G015082P04AtanShifted.hi = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28fb3cf5b42ce000
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P04AtanSeries.lo) = q11EdgeS001G015082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P04AtanSeries.hi) = q11EdgeS001G015082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_188454629a0174f5 : q11EdgeS001G015082P04AtanPositive.lo = N3.frac (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c28543fe68766029 : q11EdgeS001G015082P04AtanPositive.hi = N3.frac (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P04AtanPositive_exact : atanP q11EdgeS001G015082P04AtanMagnitude = q11EdgeS001G015082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P04AtanMagnitude q11EdgeS001G015082P04AtanReduced q11EdgeS001G015082P04AtanShifted q11EdgeS001G015082P04AtanPositive
    q11EdgeS001G015082P04AtanReduced_exact q11EdgeS001G015082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P04AtanMagnitude = N3.frac (8273834182168400731691) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (8273834182168400731691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7786136351518400731690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P04AtanShifted.lo = N3.frac (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_338bce39c0e77f1c
  have hBridge24 : q11EdgeS001G015082P04AtanShifted.hi = N3.frac (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28fb3cf5b42ce000
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (24693557719026137127228109785420557631804219793724538865244087129629177618632254205199855221267674420490992900301097755414505873503753057044323303204522333 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P04AtanShifted.hi) = N3.frac (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (24693557718644676542175089922484679576924584225853091930932554025339482431940053698344270792686477831743468529014512231704826491398568771157273606721173155 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P04AtanShifted.lo) = N3.frac (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P04AtanPositive.lo = N3.frac (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_188454629a0174f5
  have hBridge46 : q11EdgeS001G015082P04AtanPositive.hi = N3.frac (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c28543fe68766029
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P04AtanShifted.hi) = q11EdgeS001G015082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P04AtanShifted.lo) = q11EdgeS001G015082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P04AtanValue_exact : atanI q11EdgeS001G015082P04AtanArgument = q11EdgeS001G015082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P04AtanArgument q11EdgeS001G015082P04AtanMagnitude q11EdgeS001G015082P04AtanPositive q11EdgeS001G015082P04AtanValue
    q11EdgeS001G015082P04AtanMagnitude_exact q11EdgeS001G015082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P04AtanArgument = N3.frac (8273834182168400731691) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (8273834182168400731691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8273834182168400731691 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P04AtanPositive.lo = N3.frac (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_188454629a0174f5
  have hBridge10 : q11EdgeS001G015082P04AtanPositive.hi = N3.frac (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c28543fe68766029
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1662373459431 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28330535877844787859436191096275239874183412402792091616198625812627515324100565218946854215551814192012125479651774486146029512706795903243331442161331749133473697234944 rfl
  have hInt13 : (60474284098038694380951213631786314501102201909203554249149698590824629390542701458623721076327028191843778094744581777469721119098214455825166234945559233599049668327219 : Int) * 1099511627776 < ((1662373459431 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11667803947643957402809937889618641368112225879545650745529580479660447691049327718530603821780095736064505023420584291688766310076789038729103324891468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P04AtanPositive.lo) = N3.frac (1662373459431) 1099511627776 := root129_rdn_cert (1662373459431 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1662373459433 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28331237715504776826278879228028479549699995715293914425027920402159089701242121310458794264062146188223477492552247931835720310398204734850254976765703023354471207927807 rfl
  have hInt17 : (60474284098075073297419842021333515884929877291364416223406939140357207307014829019135566816064528124665809356497115953623554835245128401002091382928815115500379127318733 : Int) * 1099511627776 ≤ (1662373459433 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11667102109983968435967249757865401692595642567043827936700285890128873313907771627018663773269763739853153010520110845999075512385380207122179790287096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G015082P04AtanPositive.hi) = N3.frac (1662373459433) 1099511627776 := root129_rup_cert (1662373459433 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P04AtanValue.lo = N3.frac (1662373459431) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082P04AtanValue.hi = N3.frac (1662373459433) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662373459431 : Int) * 1099511627776 = (1662373459431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P04AtanPositive.lo) = q11EdgeS001G015082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662373459433 : Int) * 1099511627776 = (1662373459433 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P04AtanPositive.hi) = q11EdgeS001G015082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P04 : EV := ⟨⟨((-184927931499 : Rat) / 274877906944), ((-184927931169 : Rat) / 274877906944)⟩, ⟨((1107387994157 : Rat) / 2199023255552), ((553693997877 : Rat) / 1099511627776)⟩, ⟨((1662373459431 : Rat) / 1099511627776), ((1662373459433 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082P04AtU_exact : edge q11EdgeS001G015082P04U q11EdgeS001G015082Y = q11EdgeS001G015082P04 := by
  refine q11Edge082_exact q11EdgeS001G015082P04U q11EdgeS001G015082Y q11EdgeS001G015082P04LogArgument q11EdgeS001G015082P04AtanArgument q11EdgeS001G015082P04LogValue q11EdgeS001G015082P04AtanValue q11EdgeS001G015082P04
    q11EdgeS001G015082P04LogArgument_exact q11EdgeS001G015082P04AtanArgument_exact q11EdgeS001G015082P04LogValue_exact q11EdgeS001G015082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P04U = N3.frac (8273834182168400731691) (5009071115120639045000) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (5009071115120639045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009071115120639044999 rfl
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (8273834182168400731691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8273834182168400731691 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P04LogValue.lo = N3.frac (1107387994157) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082P04LogValue.hi = N3.frac (553693997877) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1107387994157 : Int) * (2199023255552 : Int) = (1107387994157 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.lo) = N3.frac (1107387994157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (553693997877 : Int) * (1099511627776 : Int) = (553693997877 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.hi) = N3.frac (553693997877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P04AtanValue.lo = N3.frac (1662373459431) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082P04AtanValue.hi = N3.frac (1662373459433) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1107387994157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091635261395 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1091635261395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2203012774172814929192516845568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8273834182168400731691 : Int) * (-1091635261395 : Int) * (2203012774172814929192516845568000 : Int) = (-1806401828038057636129722809073789 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1806401828038057636129722809073789) (2203012774172814929192516845568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1662373459431 : Int) * (8605518649112558317158268928 : Int) = (1266774890460366380250234375 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.lo) = N3.frac (1266774890460366380250234375) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2203012774172814929192516845568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2203012774172814929192516845568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1806401828038057636129722809073789 : Int) * 8605518649112558317158268928 + (1266774890460366380250234375 : Int) * 2203012774172814929192516845568000) * (2203012774172814929192516845568000 : Int) = (-1482107456080203842785662809073789 : Int) * 2203012774172814929192516845568000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.lo)) = N3.frac (-1482107456080203842785662809073789) (2203012774172814929192516845568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((553693997877 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545817629899 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545817629899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8273834182168400731691 : Int) * (-545817629899 : Int) * (5507531935432037322981292113920000 : Int) = (-4516004563488487495862839038429209 : Int) * 5009071115120639045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4516004563488487495862839038429209) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1662373459433 : Int) * (8605518649112558317158268928 : Int) = (1266774890461890435971015625 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.hi) = N3.frac (1266774890461890435971015625) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4516004563488487495862839038429209 : Int) * 8605518649112558317158268928 + (1266774890461890435971015625 : Int) * 5507531935432037322981292113920000) * (5507531935432037322981292113920000 : Int) = (-3705268633592877616841389038429209 : Int) * 5507531935432037322981292113920000 * 8605518649112558317158268928 := rfl
  have hBridge77 : ((q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.hi)) = N3.frac (-3705268633592877616841389038429209) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2203012774172814929192516845568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-739711725996 : Int) * 2203012774172814929192516845568000 ≤ (-1482107456080203842785662809073789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 917746863718652922624216699764736 rfl
  have hInt80 : (-1482107456080203842785662809073789 : Int) * 1099511627776 < ((-739711725996 : Int)+1) * 2203012774172814929192516845568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285265910454162006568300145803263 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.lo))) = N3.frac (-739711725996) 1099511627776 := root129_rdn_cert (-739711725996 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5507531935432037322981292113920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-739711724676 : Int)-1) * 5507531935432037322981292113920000 < (-3705268633592877616841389038429209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3027949529094383741519353469730815 rfl
  have hInt84 : (-3705268633592877616841389038429209 : Int) * 1099511627776 ≤ (-739711724676 : Int) * 5507531935432037322981292113920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2479582406337653581461938644189184 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.hi))) = N3.frac (-739711724676) 1099511627776 := root129_rup_cert (-739711724676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P04.g.lo = N3.frac (-184927931499) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-739711725996 : Int) * 274877906944 = (-184927931499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.lo))) = q11EdgeS001G015082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P04.g.hi = N3.frac (-184927931169) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-739711724676 : Int) * 274877906944 = (-184927931169 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P04AtanValue.hi))) = q11EdgeS001G015082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P04.l.lo = N3.frac (1107387994157) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1107387994157 : Int) * 2199023255552 = (1107387994157 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.lo) = q11EdgeS001G015082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P04.l.hi = N3.frac (553693997877) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (553693997877 : Int) * 1099511627776 = (553693997877 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P04LogValue.hi) = q11EdgeS001G015082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P04.a.lo = N3.frac (1662373459431) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1662373459431 : Int) * 1099511627776 = (1662373459431 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082P04AtanValue.lo = q11EdgeS001G015082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P04.a.hi = N3.frac (1662373459433) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1662373459433 : Int) * 1099511627776 = (1662373459433 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082P04AtanValue.hi = q11EdgeS001G015082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P04_exact : edge (q11EdgeS001G015082X - pinnedEdge 4) q11EdgeS001G015082Y = q11EdgeS001G015082P04 := by
  rw [q11EdgeS001G015082P04U_exact]
  exact q11EdgeS001G015082P04AtU_exact

end Li2Lean.P0.Q11Data
end
