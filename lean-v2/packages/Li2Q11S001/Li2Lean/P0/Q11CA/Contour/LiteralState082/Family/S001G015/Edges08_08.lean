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
def q11EdgeS001G015082P08U : Rat := ((5769298624608081209191 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082P08LogArgument : Rat := ((33522655793925413622724047663339188702874481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082P08AtanArgument : Rat := ((5769298624608081209191 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082P08U_exact : q11EdgeS001G015082X - pinnedEdge 8 = q11EdgeS001G015082P08U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (40 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (5769298624608081209191 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 8) = N3.frac (5769298624608081209191) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P08U = N3.frac (5769298624608081209191) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5769298624608081209191 : Int) * 5009071115120639045000 = (5769298624608081209191 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 8) = q11EdgeS001G015082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P08LogArgument_exact : q11EdgeS001G015082P08U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P08LogArgument := by
  have hBridge1 : q11EdgeS001G015082P08U = N3.frac (5769298624608081209191) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5769298624608081209191 : Int) * (5769298624608081209191 : Int) * (25090793436335922336315924129178512025000000 : Int) = (33284806619904697543301547663339188702874481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082P08U * q11EdgeS001G015082P08U) = N3.frac (33284806619904697543301547663339188702874481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08U ^ 2) = (q11EdgeS001G015082P08U * q11EdgeS001G015082P08U) := pow_two q11EdgeS001G015082P08U
  have hBridge8 : (q11EdgeS001G015082P08U ^ 2) = N3.frac (33284806619904697543301547663339188702874481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33284806619904697543301547663339188702874481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (33522655793925413622724047663339188702874481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P08U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (33522655793925413622724047663339188702874481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P08LogArgument = N3.frac (33522655793925413622724047663339188702874481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33522655793925413622724047663339188702874481 : Int) * 25090793436335922336315924129178512025000000 = (33522655793925413622724047663339188702874481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082P08U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P08AtanArgument_exact : q11EdgeS001G015082P08U / q11EdgeS001G015082Y = q11EdgeS001G015082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P08U = N3.frac (5769298624608081209191) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5769298624608081209191 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (5769298624608081209191 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P08U / q11EdgeS001G015082Y) = N3.frac (5769298624608081209191) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P08AtanArgument = N3.frac (5769298624608081209191) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5769298624608081209191 : Int) * 487697830650000000000 = (5769298624608081209191 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P08U / q11EdgeS001G015082Y) = q11EdgeS001G015082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P08LogK : Int := 1
def q11EdgeS001G015082P08LogDown : Rat := ((367251736507 : Rat) / 549755813888)
def q11EdgeS001G015082P08LogUp : Rat := ((734503473015 : Rat) / 1099511627776)
def q11EdgeS001G015082P08LogY : Rat := ((-182504077381 : Rat) / 917007550395)
theorem q11EdgeS001G015082P08LogK_exact : logRed q11EdgeS001G015082P08LogArgument = q11EdgeS001G015082P08LogK := by
  have hBridge1 : q11EdgeS001G015082P08LogArgument = N3.frac (33522655793925413622724047663339188702874481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10155122966131485044414442116410233586363921 : Int) * 33522655793925413622724047663339188702874481 + (-13567793007518621792992870266492334263101826 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P08LogArgument.num = (33522655793925413622724047663339188702874481 : Int) ∧ q11EdgeS001G015082P08LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (10155122966131485044414442116410233586363921) (-13567793007518621792992870266492334263101826) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33522655793925413622724047663339188702874481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33522655793925413622724047663339188702874481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33522655793925413622724047663339188702874481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33522655793925413622724047663339188702874481 : Int) * 1 * (25090793436335922336315924129178512025000000 : Int) = (33522655793925413622724047663339188702874481 : Int) * 25090793436335922336315924129178512025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P08LogArgument / pow2z (0 : Int)) = N3.frac (33522655793925413622724047663339188702874481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt41 : (4 : Int) * 25090793436335922336315924129178512025000000 < (33522655793925413622724047663339188702874481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204793636432551522908446473303518008623442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33522655793925413622724047663339188702874481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G015082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G015082P08LogDown_exact : rdn (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK) = q11EdgeS001G015082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogArgument = N3.frac (33522655793925413622724047663339188702874481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50181586872671844672631848258357024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33522655793925413622724047663339188702874481 : Int) * 1 * (50181586872671844672631848258357024050000000 : Int) = (33522655793925413622724047663339188702874481 : Int) * 25090793436335922336315924129178512025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK) = N3.frac (33522655793925413622724047663339188702874481) (50181586872671844672631848258357024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50181586872671844672631848258357024050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734503473014 : Int) * 50181586872671844672631848258357024050000000 ≤ (33522655793925413622724047663339188702874481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22268227473356367988399296022226627821184256 rfl
  have hInt18 : (33522655793925413622724047663339188702874481 : Int) * 1099511627776 < ((734503473014 : Int)+1) * 50181586872671844672631848258357024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27913359399315476684232552236130396228815743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK)) = N3.frac (734503473014) 1099511627776 := root129_rdn_cert (734503473014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P08LogDown = N3.frac (367251736507) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734503473014 : Int) * 549755813888 = (367251736507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK)) = q11EdgeS001G015082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P08LogUp_exact : rup (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK) = q11EdgeS001G015082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogArgument = N3.frac (33522655793925413622724047663339188702874481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50181586872671844672631848258357024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33522655793925413622724047663339188702874481 : Int) * 1 * (50181586872671844672631848258357024050000000 : Int) = (33522655793925413622724047663339188702874481 : Int) * 25090793436335922336315924129178512025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK) = N3.frac (33522655793925413622724047663339188702874481) (50181586872671844672631848258357024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50181586872671844672631848258357024050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734503473015 : Int)-1) * 50181586872671844672631848258357024050000000 < (33522655793925413622724047663339188702874481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22268227473356367988399296022226627821184255 rfl
  have hInt18 : (33522655793925413622724047663339188702874481 : Int) * 1099511627776 ≤ (734503473015 : Int) * 50181586872671844672631848258357024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27913359399315476684232552236130396228815744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK)) = N3.frac (734503473015) 1099511627776 := root129_rup_cert (734503473015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P08LogUp = N3.frac (734503473015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734503473015 : Int) * 1099511627776 = (734503473015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P08LogArgument / pow2z q11EdgeS001G015082P08LogK)) = q11EdgeS001G015082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P08LogY_exact : logCoordinate q11EdgeS001G015082P08LogDown = q11EdgeS001G015082P08LogY := by
  have hBridge1 : q11EdgeS001G015082P08LogDown = N3.frac (367251736507) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367251736507 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182504077381 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P08LogDown - (1 : Rat)) = N3.frac (-182504077381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367251736507 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917007550395 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P08LogDown + (1 : Rat)) = N3.frac (917007550395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182504077381 : Int) * 549755813888 * (917007550395 : Int) = (-182504077381 : Int) * 549755813888 * (917007550395 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P08LogDown - (1 : Rat)) / (q11EdgeS001G015082P08LogDown + (1 : Rat))) = N3.frac (-182504077381) (917007550395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P08LogDown = ((q11EdgeS001G015082P08LogDown - (1 : Rat)) / (q11EdgeS001G015082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P08LogDown = N3.frac (-182504077381) (917007550395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt23 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182504077381 : Int) * 917007550395 = (-182504077381 : Int) * 917007550395 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P08LogDown = q11EdgeS001G015082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P08LogH0 : Rat := ((3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548 : Rat) / 3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125)
def q11EdgeS001G015082P08LogH1 : Rat := ((1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543 : Rat) / 4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125)
def q11EdgeS001G015082P08LogH2 : Rat := ((1047158049242957440859834406547634968774210774268140011500007893559333088 : Rat) / 5087280509604101194849241384544979644064295436194760011817617195234578125)
def q11EdgeS001G015082P08LogH3 : Rat := ((891743146582594382899200836517279411995512351183 : Rat) / 6049783901720459416763286284173994305595644183125)
def q11EdgeS001G015082P08LogH4 : Rat := ((117897542798049795476404 : Rat) / 1027770146921758123468475)
def q11EdgeS001G015082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P08LogP1 : Rat := ((33307738260690035819161 : Rat) / 840902847481438464656025)
def q11EdgeS001G015082P08LogP2 : Rat := ((1109405428042634892509754711031445192294743921 : Rat) / 707117598902391360400903591656700633121568800625)
def q11EdgeS001G015082P08LogP3 : Rat := ((36951785622232876603779203820723120869698461420888896246881960070281 : Rat) / 594617202421258581216145096894867750604917648386400520861799412430015625)
def q11EdgeS001G015082P08LogP4 : Rat := ((1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241 : Rat) / 500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625)
def q11EdgeS001G015082P08LogP5 : Rat := ((40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801 : Rat) / 420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625)
def q11EdgeS001G015082P08LogP6 : Rat := ((1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961 : Rat) / 353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625)
theorem q11EdgeS001G015082P08LogH6_exact : hsum (q11EdgeS001G015082P08LogY ^ 2) 6 0 = q11EdgeS001G015082P08LogH6 := by
  have hBridge1 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt2 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge6 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge8 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P08LogH5_exact : hsum (q11EdgeS001G015082P08LogY ^ 2) 5 1 = q11EdgeS001G015082P08LogH5 := by
  have hBridge1 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt2 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge6 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge8 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33307738260690035819161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840902847481438464656025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH6)) = q11EdgeS001G015082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 5 0 q11EdgeS001G015082P08LogH6 q11EdgeS001G015082P08LogH5 q11EdgeS001G015082P08LogH6_exact hBridge32
theorem q11EdgeS001G015082P08LogH4_exact : hsum (q11EdgeS001G015082P08LogY ^ 2) 4 2 = q11EdgeS001G015082P08LogH4 := by
  have hBridge1 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt2 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge6 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge8 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogH4 = N3.frac (117897542798049795476404) (1027770146921758123468475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9249931322295823111216275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33307738260690035819161 : Int) * (1 : Int) * (9249931322295823111216275 : Int) = (33307738260690035819161 : Int) * 840902847481438464656025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH5) = N3.frac (33307738260690035819161) (9249931322295823111216275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9249931322295823111216275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1027770146921758123468475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9249931322295823111216275 + (33307738260690035819161 : Int) * 9) * (1027770146921758123468475 : Int) = (117897542798049795476404 : Int) * 9 * 9249931322295823111216275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH5)) = N3.frac (117897542798049795476404) (1027770146921758123468475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1027770146921758123468475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1027770146921758123468475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117897542798049795476404 : Int) * 1027770146921758123468475 = (117897542798049795476404 : Int) * 1027770146921758123468475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH5)) = q11EdgeS001G015082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 4 1 q11EdgeS001G015082P08LogH5 q11EdgeS001G015082P08LogH4 q11EdgeS001G015082P08LogH5_exact hBridge32
theorem q11EdgeS001G015082P08LogH3_exact : hsum (q11EdgeS001G015082P08LogY ^ 2) 3 3 = q11EdgeS001G015082P08LogH3 := by
  have hBridge1 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt2 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge6 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge8 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogH3 = N3.frac (891743146582594382899200836517279411995512351183) (6049783901720459416763286284173994305595644183125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P08LogH4 = N3.frac (117897542798049795476404) (1027770146921758123468475) := rfl
  have hInt19 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1027770146921758123468475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864254843102922773823326612024856329370806311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33307738260690035819161 : Int) * (117897542798049795476404 : Int) * (864254843102922773823326612024856329370806311875 : Int) = (3926900497095944153696317784631868946386577044 : Int) * 840902847481438464656025 * 1027770146921758123468475 := rfl
  have hBridge23 : ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH4) = N3.frac (3926900497095944153696317784631868946386577044) (864254843102922773823326612024856329370806311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (864254843102922773823326612024856329370806311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6049783901720459416763286284173994305595644183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 864254843102922773823326612024856329370806311875 + (3926900497095944153696317784631868946386577044 : Int) * 7) * (6049783901720459416763286284173994305595644183125 : Int) = (891743146582594382899200836517279411995512351183 : Int) * 7 * 864254843102922773823326612024856329370806311875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH4)) = N3.frac (891743146582594382899200836517279411995512351183) (6049783901720459416763286284173994305595644183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6049783901720459416763286284173994305595644183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6049783901720459416763286284173994305595644183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (891743146582594382899200836517279411995512351183 : Int) * 6049783901720459416763286284173994305595644183125 = (891743146582594382899200836517279411995512351183 : Int) * 6049783901720459416763286284173994305595644183125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH4)) = q11EdgeS001G015082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 3 2 q11EdgeS001G015082P08LogH4 q11EdgeS001G015082P08LogH3 q11EdgeS001G015082P08LogH4_exact hBridge32
theorem q11EdgeS001G015082P08LogH2_exact : hsum (q11EdgeS001G015082P08LogY ^ 2) 2 4 = q11EdgeS001G015082P08LogH2 := by
  have hBridge1 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt2 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge6 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge8 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogH2 = N3.frac (1047158049242957440859834406547634968774210774268140011500007893559333088) (5087280509604101194849241384544979644064295436194760011817617195234578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P08LogH3 = N3.frac (891743146582594382899200836517279411995512351183) (6049783901720459416763286284173994305595644183125) := rfl
  have hInt19 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6049783901720459416763286284173994305595644183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33307738260690035819161 : Int) * (891743146582594382899200836517279411995512351183 : Int) * (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) = (29701947322137201889986129638639039961351687029188009136484454512417463 : Int) * 840902847481438464656025 * 6049783901720459416763286284173994305595644183125 := rfl
  have hBridge23 : ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH3) = N3.frac (29701947322137201889986129638639039961351687029188009136484454512417463) (5087280509604101194849241384544979644064295436194760011817617195234578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5087280509604101194849241384544979644064295436194760011817617195234578125 + (29701947322137201889986129638639039961351687029188009136484454512417463 : Int) * 5) * (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) = (1047158049242957440859834406547634968774210774268140011500007893559333088 : Int) * 5 * 5087280509604101194849241384544979644064295436194760011817617195234578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH3)) = N3.frac (1047158049242957440859834406547634968774210774268140011500007893559333088) (5087280509604101194849241384544979644064295436194760011817617195234578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1047158049242957440859834406547634968774210774268140011500007893559333088 : Int) * 5087280509604101194849241384544979644064295436194760011817617195234578125 = (1047158049242957440859834406547634968774210774268140011500007893559333088 : Int) * 5087280509604101194849241384544979644064295436194760011817617195234578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH3)) = q11EdgeS001G015082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 2 3 q11EdgeS001G015082P08LogH3 q11EdgeS001G015082P08LogH2 q11EdgeS001G015082P08LogH3_exact hBridge32
theorem q11EdgeS001G015082P08LogH1_exact : hsum (q11EdgeS001G015082P08LogY ^ 2) 1 5 = q11EdgeS001G015082P08LogH1 := by
  have hBridge1 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt2 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge6 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge8 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogH1 = N3.frac (1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543) (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P08LogH2 = N3.frac (1047158049242957440859834406547634968774210774268140011500007893559333088) (5087280509604101194849241384544979644064295436194760011817617195234578125) := rfl
  have hInt19 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5087280509604101194849241384544979644064295436194760011817617195234578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33307738260690035819161 : Int) * (1047158049242957440859834406547634968774210774268140011500007893559333088 : Int) * (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) = (34878466221759194150779192673845031808859595105040471747749040959707454182451727383334931699168 : Int) * 840902847481438464656025 * 5087280509604101194849241384544979644064295436194760011817617195234578125 := rfl
  have hBridge23 : ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH2) = N3.frac (34878466221759194150779192673845031808859595105040471747749040959707454182451727383334931699168) (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 + (34878466221759194150779192673845031808859595105040471747749040959707454182451727383334931699168 : Int) * 3) * (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) = (1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543 : Int) * 3 * 4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH2)) = N3.frac (1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543) (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543 : Int) * 4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 = (1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543 : Int) * 4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH2)) = q11EdgeS001G015082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 1 4 q11EdgeS001G015082P08LogH2 q11EdgeS001G015082P08LogH1 q11EdgeS001G015082P08LogH2_exact hBridge32
theorem q11EdgeS001G015082P08LogH0_exact : hsum (q11EdgeS001G015082P08LogY ^ 2) 0 6 = q11EdgeS001G015082P08LogH0 := by
  have hBridge1 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt2 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge6 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge8 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P08LogH0 = N3.frac (3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548) (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P08LogH1 = N3.frac (1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543) (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125) := rfl
  have hInt19 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33307738260690035819161 : Int) * (1460848021709396545965161772579148082589611128902034446234509915191932282690050929947256303183543 : Int) * (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) = (48657543545743415396885637156709963861785165711529329314203456136214547196721386711977278465683619813146856666139267423 : Int) * 840902847481438464656025 * 4277908666462912055443147739715909152342254601390981923460282622696674485522797607691764114453125 := rfl
  have hBridge23 : ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH1) = N3.frac (48657543545743415396885637156709963861785165711529329314203456136214547196721386711977278465683619813146856666139267423) (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 + (48657543545743415396885637156709963861785165711529329314203456136214547196721386711977278465683619813146856666139267423 : Int) * 1) * (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) = (3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548 : Int) * 1 * 3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH1)) = N3.frac (3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548) (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548 : Int) * 3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 = (3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548 : Int) * 3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P08LogY ^ 2) * q11EdgeS001G015082P08LogH1)) = q11EdgeS001G015082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 0 5 q11EdgeS001G015082P08LogH1 q11EdgeS001G015082P08LogH0 q11EdgeS001G015082P08LogH1_exact hBridge32
theorem q11EdgeS001G015082P08LogP0_exact : (q11EdgeS001G015082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P08LogP0 := by
  have hBridge1 : q11EdgeS001G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P08LogP1_exact : (q11EdgeS001G015082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P08LogP1 := by
  have hBridge1 : q11EdgeS001G015082P08LogP1 = N3.frac (33307738260690035819161) (840902847481438464656025) := rfl
  have hBridge2 : q11EdgeS001G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt4 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge8 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge10 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33307738260690035819161 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 1 * 840902847481438464656025 := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogP0 * (q11EdgeS001G015082P08LogY ^ 2)) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33307738260690035819161 : Int) * 840902847481438464656025 = (33307738260690035819161 : Int) * 840902847481438464656025 := rfl
  have hBridge19 : (q11EdgeS001G015082P08LogP0 * (q11EdgeS001G015082P08LogY ^ 2)) = q11EdgeS001G015082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 0 q11EdgeS001G015082P08LogP0 q11EdgeS001G015082P08LogP1 q11EdgeS001G015082P08LogP0_exact hBridge19
theorem q11EdgeS001G015082P08LogP2_exact : (q11EdgeS001G015082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P08LogP2 := by
  have hBridge1 : q11EdgeS001G015082P08LogP2 = N3.frac (1109405428042634892509754711031445192294743921) (707117598902391360400903591656700633121568800625) := rfl
  have hBridge2 : q11EdgeS001G015082P08LogP1 = N3.frac (33307738260690035819161) (840902847481438464656025) := rfl
  have hBridge3 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt4 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge8 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge10 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge9.trans hBridge8
  have hInt11 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707117598902391360400903591656700633121568800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33307738260690035819161 : Int) * (33307738260690035819161 : Int) * (707117598902391360400903591656700633121568800625 : Int) = (1109405428042634892509754711031445192294743921 : Int) * 840902847481438464656025 * 840902847481438464656025 := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogP1 * (q11EdgeS001G015082P08LogY ^ 2)) = N3.frac (1109405428042634892509754711031445192294743921) (707117598902391360400903591656700633121568800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707117598902391360400903591656700633121568800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707117598902391360400903591656700633121568800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109405428042634892509754711031445192294743921 : Int) * 707117598902391360400903591656700633121568800625 = (1109405428042634892509754711031445192294743921 : Int) * 707117598902391360400903591656700633121568800625 := rfl
  have hBridge19 : (q11EdgeS001G015082P08LogP1 * (q11EdgeS001G015082P08LogY ^ 2)) = q11EdgeS001G015082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 1 q11EdgeS001G015082P08LogP1 q11EdgeS001G015082P08LogP2 q11EdgeS001G015082P08LogP1_exact hBridge19
theorem q11EdgeS001G015082P08LogP3_exact : (q11EdgeS001G015082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P08LogP3 := by
  have hBridge1 : q11EdgeS001G015082P08LogP3 = N3.frac (36951785622232876603779203820723120869698461420888896246881960070281) (594617202421258581216145096894867750604917648386400520861799412430015625) := rfl
  have hBridge2 : q11EdgeS001G015082P08LogP2 = N3.frac (1109405428042634892509754711031445192294743921) (707117598902391360400903591656700633121568800625) := rfl
  have hBridge3 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt4 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge8 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge10 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge9.trans hBridge8
  have hInt11 : (707117598902391360400903591656700633121568800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594617202421258581216145096894867750604917648386400520861799412430015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109405428042634892509754711031445192294743921 : Int) * (33307738260690035819161 : Int) * (594617202421258581216145096894867750604917648386400520861799412430015625 : Int) = (36951785622232876603779203820723120869698461420888896246881960070281 : Int) * 707117598902391360400903591656700633121568800625 * 840902847481438464656025 := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogP2 * (q11EdgeS001G015082P08LogY ^ 2)) = N3.frac (36951785622232876603779203820723120869698461420888896246881960070281) (594617202421258581216145096894867750604917648386400520861799412430015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594617202421258581216145096894867750604917648386400520861799412430015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594617202421258581216145096894867750604917648386400520861799412430015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36951785622232876603779203820723120869698461420888896246881960070281 : Int) * 594617202421258581216145096894867750604917648386400520861799412430015625 = (36951785622232876603779203820723120869698461420888896246881960070281 : Int) * 594617202421258581216145096894867750604917648386400520861799412430015625 := rfl
  have hBridge19 : (q11EdgeS001G015082P08LogP2 * (q11EdgeS001G015082P08LogY ^ 2)) = q11EdgeS001G015082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 2 q11EdgeS001G015082P08LogP2 q11EdgeS001G015082P08LogP3 q11EdgeS001G015082P08LogP2_exact hBridge19
theorem q11EdgeS001G015082P08LogP4_exact : (q11EdgeS001G015082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P08LogP4 := by
  have hBridge1 : q11EdgeS001G015082P08LogP4 = N3.frac (1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241) (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625) := rfl
  have hBridge2 : q11EdgeS001G015082P08LogP3 = N3.frac (36951785622232876603779203820723120869698461420888896246881960070281) (594617202421258581216145096894867750604917648386400520861799412430015625) := rfl
  have hBridge3 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt4 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge8 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge10 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge9.trans hBridge8
  have hInt11 : (594617202421258581216145096894867750604917648386400520861799412430015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36951785622232876603779203820723120869698461420888896246881960070281 : Int) * (33307738260690035819161 : Int) * (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 : Int) = (1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241 : Int) * 594617202421258581216145096894867750604917648386400520861799412430015625 * 840902847481438464656025 := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogP3 * (q11EdgeS001G015082P08LogY ^ 2)) = N3.frac (1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241) (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241 : Int) * 500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 = (1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241 : Int) * 500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 := rfl
  have hBridge19 : (q11EdgeS001G015082P08LogP3 * (q11EdgeS001G015082P08LogY ^ 2)) = q11EdgeS001G015082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 3 q11EdgeS001G015082P08LogP3 q11EdgeS001G015082P08LogP4 q11EdgeS001G015082P08LogP3_exact hBridge19
theorem q11EdgeS001G015082P08LogP5_exact : (q11EdgeS001G015082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P08LogP5 := by
  have hBridge1 : q11EdgeS001G015082P08LogP5 = N3.frac (40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801) (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625) := rfl
  have hBridge2 : q11EdgeS001G015082P08LogP4 = N3.frac (1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241) (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625) := rfl
  have hBridge3 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt4 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge8 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge10 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge9.trans hBridge8
  have hInt11 : (500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1230780403770461946346854572793031888395068977828369845301065092655177084460229642966454241 : Int) * (33307738260690035819161 : Int) * (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 : Int) = (40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801 : Int) * 500015298677483227259588696849911459364679109253491393651201864990520394411755564535401000390625 * 840902847481438464656025 := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogP4 * (q11EdgeS001G015082P08LogY ^ 2)) = N3.frac (40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801) (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801 : Int) * 420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 = (40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801 : Int) * 420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 := rfl
  have hBridge19 : (q11EdgeS001G015082P08LogP4 * (q11EdgeS001G015082P08LogY ^ 2)) = q11EdgeS001G015082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 4 q11EdgeS001G015082P08LogP4 q11EdgeS001G015082P08LogP5 q11EdgeS001G015082P08LogP4_exact hBridge19
theorem q11EdgeS001G015082P08LogP6_exact : (q11EdgeS001G015082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P08LogP6 := by
  have hBridge1 : q11EdgeS001G015082P08LogP6 = N3.frac (1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961) (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625) := rfl
  have hBridge2 : q11EdgeS001G015082P08LogP5 = N3.frac (40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801) (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625) := rfl
  have hBridge3 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hInt4 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge8 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge10 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge9.trans hBridge8
  have hInt11 : (420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40994511545172946192334252327037253517069467450974572161473465138448878061027339811402938064705492474232057511801 : Int) * (33307738260690035819161 : Int) * (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 : Int) = (1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961 : Int) * 420464288442177578297147435862625723523838160596177648952896069086913896827409361212586857792472950085837341281259765625 * 840902847481438464656025 := rfl
  have hBridge15 : (q11EdgeS001G015082P08LogP5 * (q11EdgeS001G015082P08LogY ^ 2)) = N3.frac (1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961) (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961 : Int) * 353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 = (1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961 : Int) * 353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 := rfl
  have hBridge19 : (q11EdgeS001G015082P08LogP5 * (q11EdgeS001G015082P08LogY ^ 2)) = q11EdgeS001G015082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08LogY ^ 2) 5 q11EdgeS001G015082P08LogP5 q11EdgeS001G015082P08LogP6 q11EdgeS001G015082P08LogP5_exact hBridge19
def q11EdgeS001G015082P08LogPositive : QI := ⟨((318551077949 : Rat) / 1099511627776), ((318551081471 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082P08LogPositive_exact : logPos q11EdgeS001G015082P08LogArgument q11EdgeS001G015082P08LogK = q11EdgeS001G015082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P08LogArgument q11EdgeS001G015082P08LogK q11EdgeS001G015082P08LogDown q11EdgeS001G015082P08LogUp q11EdgeS001G015082P08LogY q11EdgeS001G015082P08LogH0 q11EdgeS001G015082P08LogP6 q11EdgeS001G015082P08LogPositive
    q11EdgeS001G015082P08LogDown_exact q11EdgeS001G015082P08LogUp_exact q11EdgeS001G015082P08LogY_exact q11EdgeS001G015082P08LogH0_exact q11EdgeS001G015082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P08LogDown = N3.frac (367251736507) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082P08LogUp = N3.frac (734503473015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P08LogY = N3.frac (-182504077381) (917007550395) := rfl
  have hBridge7 : q11EdgeS001G015082P08LogH0 = N3.frac (3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548) (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125) := rfl
  have hBridge8 : q11EdgeS001G015082P08LogP6 = N3.frac (1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961) (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367251736507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367251736506 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917007550395 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917007550394 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182504077381 : Int) * 1 < (0 : Int) * 917007550395 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182504077380 rfl
  have hBridge16 : q11EdgeS001G015082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082P08LogY) = N3.frac (182504077381) (917007550395) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182504077381) (917007550395))
  have hInt18 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182504077381 : Int) * (3645963122439929363050258143981396709565733873034382548133425380546477886720112588197442617356841081658644109850250595548 : Int) * (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 : Int) = (-665403135826049245998298354501206264507043477670319781838098622763843772304972780085418254744400098456748924451649999012133526099788 : Int) * 917007550395 * 3597305578894185947653372506824686745703948707322853218819221924410263339523391201485465338891157461845497253184111328125 := rfl
  have hBridge22 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0) = N3.frac (-665403135826049245998298354501206264507043477670319781838098622763843772304972780085418254744400098456748924451649999012133526099788) (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-665403135826049245998298354501206264507043477670319781838098622763843772304972780085418254744400098456748924451649999012133526099788 : Int) * (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 : Int) = (-1330806271652098491996596709002412529014086955340639563676197245527687544609945560170836509488800196913497848903299998024267052199576 : Int) * 1 * 3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) = N3.frac (-1330806271652098491996596709002412529014086955340639563676197245527687544609945560170836509488800196913497848903299998024267052199576) (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324226008760086914052164612700681960325195547480702478781236985279610632386015049719817923191304531184017006431177289312551002618170475322514604295654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182504077381 : Int) * (1365434460671456339562511380722995903079019885793465089738515898275913741728929688992049226230179620932242368626007207695822066459418961 : Int) * (324226008760086914052164612700681960325195547480702478781236985279610632386015049719817923191304531184017006431177289312551002618170475322514604295654296875 : Int) = (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141 : Int) * 917007550395 * 353569617415284001939926701731529814712257571564553354018991894278415520293198152189700786080084859369351415896503229480970169736538437744140625 := rfl
  have hBridge32 : ((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) = N3.frac (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141) (324226008760086914052164612700681960325195547480702478781236985279610632386015049719817923191304531184017006431177289312551002618170475322514604295654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917007550395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182504077381 : Int) * (-182504077381 : Int) * (840902847481438464656025 : Int) = (33307738260690035819161 : Int) * 917007550395 * 917007550395 := rfl
  have hBridge37 : (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) = N3.frac (33307738260690035819161) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082P08LogY ^ 2) = (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogY) := pow_two q11EdgeS001G015082P08LogY
  have hBridge39 : (q11EdgeS001G015082P08LogY ^ 2) = N3.frac (33307738260690035819161) (840902847481438464656025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840902847481438464656025 - (33307738260690035819161 : Int) * 1) * (840902847481438464656025 : Int) = (807595109220748428836864 : Int) * 1 * 840902847481438464656025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2)) = N3.frac (807595109220748428836864) (840902847481438464656025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324226008760086914052164612700681960325195547480702478781236985279610632386015049719817923191304531184017006431177289312551002618170475322514604295654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840902847481438464656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311383579852355637965931567358146987104677928974652479844497453900936022862690059306943480180198434366311836647426965073300288932008625561613107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807595109220748428836864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141 : Int) * 840902847481438464656025 * (311383579852355637965931567358146987104677928974652479844497453900936022862690059306943480180198434366311836647426965073300288932008625561613107200000000000 : Int) = (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141 : Int) * 324226008760086914052164612700681960325195547480702478781236985279610632386015049719817923191304531184017006431177289312551002618170475322514604295654296875 * (807595109220748428836864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))) = N3.frac (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141) (311383579852355637965931567358146987104677928974652479844497453900936022862690059306943480180198434366311836647426965073300288932008625561613107200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311383579852355637965931567358146987104677928974652479844497453900936022862690059306943480180198434366311836647426965073300288932008625561613107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141 : Int) * (155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 : Int) = (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141 : Int) * 1 * 311383579852355637965931567358146987104677928974652479844497453900936022862690059306943480180198434366311836647426965073300288932008625561613107200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2)))) = N3.frac (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141) (155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G015082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G015082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G015082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734503473015 : Int) * 549755813888 - (367251736507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G015082P08LogUp - q11EdgeS001G015082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734503473014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367251736507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734503473014 : Int) = (1 : Int) * 1099511627776 * (367251736507 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082P08LogUp - q11EdgeS001G015082P08LogDown) / q11EdgeS001G015082P08LogDown) = N3.frac (1) (734503473014) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2397653564863138412337673068657731800706020053104824094802630395037207376042713456663464797387527944620601142185187631064412224776466416824420925440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1330806271652098491996596709002412529014086955340639563676197245527687544609945560170836509488800196913497848903299998024267052199576 : Int) * 155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 - (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141 : Int) * 3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375) * (2397653564863138412337673068657731800706020053104824094802630395037207376042713456663464797387527944620601142185187631064412224776466416824420925440000000000 : Int) = (-967277376513519426372194463216198782608640884287247975511069752233080518450235705839665374332926087854517666971782846696779387029070475544816800396122938269 : Int) * 3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 * 155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) = N3.frac (-967277376513519426372194463216198782608640884287247975511069752233080518450235705839665374332926087854517666971782846696779387029070475544816800396122938269) (2397653564863138412337673068657731800706020053104824094802630395037207376042713456663464797387527944620601142185187631064412224776466416824420925440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2397653564863138412337673068657731800706020053104824094802630395037207376042713456663464797387527944620601142185187631064412224776466416824420925440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-967277376513519426372194463216198782608640884287247975511069752233080518450235705839665374332926087854517666971782846696779387029070475544816800396122938269 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2397653564863138412337673068657731800706020053104824094802630395037207376042713456663464797387527944620601142185187631064412224776466416824420925440000000000) * (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 : Int) = (33918429293499361198310739728514202976679709109450393939834651463323319698416440996118130786386898952289781877244899647452482642716157026437058624719872587321791351 : Int) * 2397653564863138412337673068657731800706020053104824094802630395037207376042713456663464797387527944620601142185187631064412224776466416824420925440000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) + ((q11EdgeS001G015082P08LogK : Rat) * L2.lo)) = N3.frac (33918429293499361198310739728514202976679709109450393939834651463323319698416440996118130786386898952289781877244899647452482642716157026437058624719872587321791351) (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1330806271652098491996596709002412529014086955340639563676197245527687544609945560170836509488800196913497848903299998024267052199576 : Int) * 155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 + (249197356469067469013479588714162796021679421394488335321760214555046086008977832686113215877673876456147208601567546082382049127517122754642621141 : Int) * 3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375) * (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 : Int) = (-4836386844191204235624582088005137251062133834097608982804145121614329550774081283815740638003195194110811360612244108842494838458516812086447097765651035631 : Int) * 3298756376924024868765250821043746412391202293980856428591555611243333439973217152477482455613258829613165112103063042938876318359375 * 155691789926177818982965783679073493552338964487326239922248726950468011431345029653471740090099217183155918323713482536650144466004312780806553600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) = N3.frac (-4836386844191204235624582088005137251062133834097608982804145121614329550774081283815740638003195194110811360612244108842494838458516812086447097765651035631) (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734503473014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4836386844191204235624582088005137251062133834097608982804145121614329550774081283815740638003195194110811360612244108842494838458516812086447097765651035631 : Int) * 734503473014 + (1 : Int) * 11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000) * (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 : Int) = (-4836386844174882641153255211462118115369515548678237733255740436289804902296833454925580852905957012644001189133902217720859322815939089509924652965651035631 : Int) * 11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 * 734503473014 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) + ((q11EdgeS001G015082P08LogUp - q11EdgeS001G015082P08LogDown) / q11EdgeS001G015082P08LogDown)) = N3.frac (-4836386844174882641153255211462118115369515548678237733255740436289804902296833454925580852905957012644001189133902217720859322815939089509924652965651035631) (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4836386844174882641153255211462118115369515548678237733255740436289804902296833454925580852905957012644001189133902217720859322815939089509924652965651035631 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000) * (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 : Int) = (33918429668428213646745362506279744868626752450283311940841862646342087378380876799320592267235404752210723964275658001809324615766344783951525520607040436912827529 : Int) * 11988267824315692061688365343288659003530100265524120474013151975186036880213567283317323986937639723103005710925938155322061123882332084122104627200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) + ((q11EdgeS001G015082P08LogUp - q11EdgeS001G015082P08LogDown) / q11EdgeS001G015082P08LogDown)) + ((q11EdgeS001G015082P08LogK : Rat) * L2.hi)) = N3.frac (33918429668428213646745362506279744868626752450283311940841862646342087378380876799320592267235404752210723964275658001809324615766344783951525520607040436912827529) (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318551077949 : Int) * 117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 ≤ (33918429293499361198310739728514202976679709109450393939834651463323319698416440996118130786386898952289781877244899647452482642716157026437058624719872587321791351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27630033179692479811169747750175868116902805267605902608414033821640360926440027881996243555073007178861673592068403031172248781192534572154348501503508654248165376 rfl
  have hInt115 : (33918429293499361198310739728514202976679709109450393939834651463323319698416440996118130786386898952289781877244899647452482642716157026437058624719872587321791351 : Int) * 1099511627776 < ((318551077949 : Int)+1) * 117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89442894792140450478755695055377442464445830137903086395620653436035780481895590119149498504864880742066116553692711766894754381720864686850579498496491345751834623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) + ((q11EdgeS001G015082P08LogK : Rat) * L2.lo))) = N3.frac (318551077949) 1099511627776 := root129_rdn_cert (318551077949 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318551081471 : Int)-1) * 117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 < (33918429668428213646745362506279744868626752450283311940841862646342087378380876799320592267235404752210723964275658001809324615766344783951525520607040436912827529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52483500122020122481203295094381640857980381401826394757436100899222293945321462345518512242221643814728347145785538388465577170272416181568702435877232625533845503 rfl
  have hInt119 : (33918429668428213646745362506279744868626752450283311940841862646342087378380876799320592267235404752210723964275658001809324615766344783951525520607040436912827529 : Int) * 1099511627776 ≤ (318551081471 : Int) * 117072927971832930289925442805553310581348635405508989004034687257676141408335618001145742059937887920927790145761114798067003162913399259004928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64589427849812807808722147711171669723368254003682594246598586358453847463014155655627229817716244106199442999975576409601425992640983077436225564122767374466154496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) + ((q11EdgeS001G015082P08LogUp - q11EdgeS001G015082P08LogDown) / q11EdgeS001G015082P08LogDown)) + ((q11EdgeS001G015082P08LogK : Rat) * L2.hi))) = N3.frac (318551081471) 1099511627776 := root129_rup_cert (318551081471 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082P08LogPositive.lo = N3.frac (318551077949) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G015082P08LogPositive.hi = N3.frac (318551081471) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318551077949 : Int) * 1099511627776 = (318551077949 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) + ((q11EdgeS001G015082P08LogK : Rat) * L2.lo))) = q11EdgeS001G015082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318551081471 : Int) * 1099511627776 = (318551081471 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082P08LogY * q11EdgeS001G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P08LogY) * q11EdgeS001G015082P08LogP6) / ((1 : Rat) - (q11EdgeS001G015082P08LogY ^ 2))))) + ((q11EdgeS001G015082P08LogUp - q11EdgeS001G015082P08LogDown) / q11EdgeS001G015082P08LogDown)) + ((q11EdgeS001G015082P08LogK : Rat) * L2.hi))) = q11EdgeS001G015082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082P08LogValue : QI := ⟨((318551077949 : Rat) / 1099511627776), ((318551081471 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082P08LogValue_exact : logI q11EdgeS001G015082P08LogArgument = q11EdgeS001G015082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P08LogArgument q11EdgeS001G015082P08LogK q11EdgeS001G015082P08LogPositive q11EdgeS001G015082P08LogValue q11EdgeS001G015082P08LogK_exact q11EdgeS001G015082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P08LogArgument = N3.frac (33522655793925413622724047663339188702874481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (33522655793925413622724047663339188702874481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33522655793925413622724047663339188702874480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P08LogPositive.lo = N3.frac (318551077949) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082P08LogPositive.hi = N3.frac (318551081471) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G015082P08LogValue.lo = N3.frac (318551077949) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082P08LogValue.hi = N3.frac (318551081471) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318551077949 : Int) * 1099511627776 = (318551077949 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082P08LogPositive.lo = q11EdgeS001G015082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318551081471 : Int) * 1099511627776 = (318551081471 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G015082P08LogPositive.hi = q11EdgeS001G015082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P08AtanMagnitude : Rat := ((5769298624608081209191 : Rat) / 487697830650000000000)
def q11EdgeS001G015082P08AtanReduced : Rat := ((487697830650000000000 : Rat) / 5769298624608081209191)
def q11EdgeS001G015082P08AtanRatio : Rat := ((487697830650000000000 : Rat) / 5769298624608081209191)
def q11EdgeS001G015082P08AtanDown : Rat := ((92945342325 : Rat) / 1099511627776)
def q11EdgeS001G015082P08AtanUp : Rat := ((46472671163 : Rat) / 549755813888)
def q11EdgeS001G015082P08AtanIndex : Nat := 0
theorem q11EdgeS001G015082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P08AtanArgument = q11EdgeS001G015082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P08AtanArgument = N3.frac (5769298624608081209191) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (5769298624608081209191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5769298624608081209191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P08AtanMagnitude = N3.frac (5769298624608081209191) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5769298624608081209191 : Int) * 487697830650000000000 = (5769298624608081209191 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082P08AtanArgument = q11EdgeS001G015082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P08AtanMagnitude = q11EdgeS001G015082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P08AtanMagnitude = N3.frac (5769298624608081209191) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (5769298624608081209191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5281600793958081209190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (5769298624608081209191 : Int) = (487697830650000000000 : Int) * 1 * (5769298624608081209191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P08AtanMagnitude) = N3.frac (487697830650000000000) (5769298624608081209191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P08AtanReduced = N3.frac (487697830650000000000) (5769298624608081209191) := rfl
  have hInt14 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 5769298624608081209191 = (487697830650000000000 : Int) * 5769298624608081209191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P08AtanMagnitude) = q11EdgeS001G015082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P08AtanIndex_exact : atIdx q11EdgeS001G015082P08AtanReduced = q11EdgeS001G015082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P08AtanReduced = N3.frac (487697830650000000000) (5769298624608081209191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5769298624608081209191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5769298624608081209190 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (487697830650000000000 : Int) * 8 < (1 : Int) * 5769298624608081209191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1867715979408081209190 rfl
  have hBridge13 : q11EdgeS001G015082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P08AtanIndex]
theorem q11EdgeS001G015082P08AtanRatio_exact : (q11EdgeS001G015082P08AtanReduced - (q11EdgeS001G015082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P08AtanReduced * ((q11EdgeS001G015082P08AtanIndex : Rat) / 4)) = q11EdgeS001G015082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P08AtanReduced = N3.frac (487697830650000000000) (5769298624608081209191) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 1 - (0 : Int) * 5769298624608081209191) * (5769298624608081209191 : Int) = (487697830650000000000 : Int) * 5769298624608081209191 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P08AtanReduced - ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (487697830650000000000) (5769298624608081209191) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5769298624608081209191 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P08AtanReduced * ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P08AtanReduced * ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (487697830650000000000 : Int) * 1 * (5769298624608081209191 : Int) = (487697830650000000000 : Int) * 5769298624608081209191 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P08AtanReduced - ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P08AtanReduced * ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (487697830650000000000) (5769298624608081209191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P08AtanRatio = N3.frac (487697830650000000000) (5769298624608081209191) := rfl
  have hInt35 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5769298624608081209191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (487697830650000000000 : Int) * 5769298624608081209191 = (487697830650000000000 : Int) * 5769298624608081209191 := rfl
  have hBridge38 : ((q11EdgeS001G015082P08AtanReduced - ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P08AtanReduced * ((q11EdgeS001G015082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P08AtanDown_exact : rdn q11EdgeS001G015082P08AtanRatio = q11EdgeS001G015082P08AtanDown := by
  have hBridge1 : q11EdgeS001G015082P08AtanRatio = N3.frac (487697830650000000000) (5769298624608081209191) := rfl
  have hInt2 : 0 < (5769298624608081209191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92945342325 : Int) * 5769298624608081209191 ≤ (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1455707184742568690925 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 < ((92945342325 : Int)+1) * 5769298624608081209191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4313591439865512518265 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P08AtanRatio) = N3.frac (92945342325) 1099511627776 := root129_rdn_cert (92945342325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92945342325 : Int) * 1099511627776 = (92945342325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P08AtanRatio) = q11EdgeS001G015082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P08AtanUp_exact : rup q11EdgeS001G015082P08AtanRatio = q11EdgeS001G015082P08AtanUp := by
  have hBridge1 : q11EdgeS001G015082P08AtanRatio = N3.frac (487697830650000000000) (5769298624608081209191) := rfl
  have hInt2 : 0 < (5769298624608081209191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92945342326 : Int)-1) * 5769298624608081209191 < (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1455707184742568690924 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 ≤ (92945342326 : Int) * 5769298624608081209191 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4313591439865512518266 rfl
  have hBridge5 : (rup q11EdgeS001G015082P08AtanRatio) = N3.frac (92945342326) 1099511627776 := root129_rup_cert (92945342326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P08AtanUp = N3.frac (46472671163) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92945342326 : Int) * 549755813888 = (46472671163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P08AtanRatio) = q11EdgeS001G015082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P08AtanH0 : Rat := ((18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507 : Rat) / (7 * 2 ^ 400))
def q11EdgeS001G015082P08AtanH1 : Rat := ((14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407 : Rat) / (21 * 2 ^ 320))
def q11EdgeS001G015082P08AtanH2 : Rat := ((12305149893974658545150510006538879622106688146615878769604282745463497807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G015082P08AtanH3 : Rat := ((1453426241182695661546700075140475218536467776101 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G015082P08AtanH4 : Rat := ((1201857680529247090374301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G015082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P08AtanP1 : Rat := ((8638836659911436405625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082P08AtanP2 : Rat := ((74629498836629782748351603935248619531640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082P08AtanP3 : Rat := ((644712050460695261390918576174256656473527048690333577209228515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082P08AtanP4 : Rat := ((5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082P08AtanP5 : Rat := ((48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082P08AtanP6 : Rat := ((415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082P08AtanH6_exact : hsum (-q11EdgeS001G015082P08AtanDown ^ 2) 6 0 = q11EdgeS001G015082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge8 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (-8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P08AtanH5_exact : hsum (-q11EdgeS001G015082P08AtanDown ^ 2) 5 1 = q11EdgeS001G015082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge8 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (-8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8638836659911436405625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH6)) = q11EdgeS001G015082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P08AtanDown ^ 2) 5 0 q11EdgeS001G015082P08AtanH6 q11EdgeS001G015082P08AtanH5 q11EdgeS001G015082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7a99bed9b2f2e66 : q11EdgeS001G015082P08AtanH4 = N3.frac (1201857680529247090374301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanH4_exact : hsum (-q11EdgeS001G015082P08AtanDown ^ 2) 4 2 = q11EdgeS001G015082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge8 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (-8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P08AtanH4 = N3.frac (1201857680529247090374301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7a99bed9b2f2e66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8638836659911436405625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-785348787264676036875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH5) = N3.frac (-785348787264676036875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-785348787264676036875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1201857680529247090374301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH5)) = N3.frac (1201857680529247090374301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1201857680529247090374301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1201857680529247090374301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH5)) = q11EdgeS001G015082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P08AtanDown ^ 2) 4 1 q11EdgeS001G015082P08AtanH5 q11EdgeS001G015082P08AtanH4 q11EdgeS001G015082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4c23cb8a33ced76 : q11EdgeS001G015082P08AtanH3 = N3.frac (1453426241182695661546700075140475218536467776101) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanH3_exact : hsum (-q11EdgeS001G015082P08AtanDown ^ 2) 3 3 = q11EdgeS001G015082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge8 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (-8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P08AtanH3 = N3.frac (1453426241182695661546700075140475218536467776101) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4c23cb8a33ced76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P08AtanH4 = N3.frac (1201857680529247090374301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7a99bed9b2f2e66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8638836659911436405625 : Int) * (1201857680529247090374301 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1153628021172465236712108225115400159923538125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH4) = N3.frac (-1153628021172465236712108225115400159923538125) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1153628021172465236712108225115400159923538125 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1453426241182695661546700075140475218536467776101 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH4)) = N3.frac (1453426241182695661546700075140475218536467776101) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1453426241182695661546700075140475218536467776101 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1453426241182695661546700075140475218536467776101 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH4)) = q11EdgeS001G015082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P08AtanDown ^ 2) 3 2 q11EdgeS001G015082P08AtanH4 q11EdgeS001G015082P08AtanH3 q11EdgeS001G015082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d135f1b0a471d10e : q11EdgeS001G015082P08AtanH2 = N3.frac (12305149893974658545150510006538879622106688146615878769604282745463497807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanH2_exact : hsum (-q11EdgeS001G015082P08AtanDown ^ 2) 2 4 = q11EdgeS001G015082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge8 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (-8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P08AtanH2 = N3.frac (12305149893974658545150510006538879622106688146615878769604282745463497807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d135f1b0a471d10e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P08AtanH3 = N3.frac (1453426241182695661546700075140475218536467776101) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4c23cb8a33ced76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8638836659911436405625 : Int) * (1453426241182695661546700075140475218536467776101 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-12555911894806352386514499732309997737139826302690787449392132716968125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH3) = N3.frac (-12555911894806352386514499732309997737139826302690787449392132716968125) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-12555911894806352386514499732309997737139826302690787449392132716968125 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12305149893974658545150510006538879622106688146615878769604282745463497807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH3)) = N3.frac (12305149893974658545150510006538879622106688146615878769604282745463497807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12305149893974658545150510006538879622106688146615878769604282745463497807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12305149893974658545150510006538879622106688146615878769604282745463497807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH3)) = q11EdgeS001G015082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P08AtanDown ^ 2) 2 3 q11EdgeS001G015082P08AtanH3 q11EdgeS001G015082P08AtanH2 q11EdgeS001G015082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25d9c17cdfa68474 : q11EdgeS001G015082P08AtanH1 = N3.frac (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanH1_exact : hsum (-q11EdgeS001G015082P08AtanDown ^ 2) 1 5 = q11EdgeS001G015082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge8 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (-8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P08AtanH1 = N3.frac (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25d9c17cdfa68474
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P08AtanH2 = N3.frac (12305149893974658545150510006538879622106688146615878769604282745463497807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d135f1b0a471d10e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8638836659911436405625 : Int) * (12305149893974658545150510006538879622106688146615878769604282745463497807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-21260436001954721009378989029252615120647743211930699688196332451646021154121832805770429992875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH2) = N3.frac (-21260436001954721009378989029252615120647743211930699688196332451646021154121832805770429992875) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-21260436001954721009378989029252615120647743211930699688196332451646021154121832805770429992875 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH2)) = N3.frac (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH2)) = q11EdgeS001G015082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P08AtanDown ^ 2) 1 4 q11EdgeS001G015082P08AtanH2 q11EdgeS001G015082P08AtanH1 q11EdgeS001G015082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f9113493d9e394a : q11EdgeS001G015082P08AtanH0 = N3.frac (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanH0_exact : hsum (-q11EdgeS001G015082P08AtanDown ^ 2) 0 6 = q11EdgeS001G015082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge8 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (-8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P08AtanH0 = N3.frac (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f9113493d9e394a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P08AtanH1 = N3.frac (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25d9c17cdfa68474
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8638836659911436405625 : Int) * (14888127943440506413737014976099106956856988426860777290564702257400600017002118351743423318577407 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-42872035158415235737256828207507732683296882790277929541968418242886091975819149910970822188401938174160071374804238125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH1) = N3.frac (-42872035158415235737256828207507732683296882790277929541968418242886091975819149910970822188401938174160071374804238125) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-42872035158415235737256828207507732683296882790277929541968418242886091975819149910970822188401938174160071374804238125 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH1)) = N3.frac (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P08AtanDown ^ 2)) * q11EdgeS001G015082P08AtanH1)) = q11EdgeS001G015082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P08AtanDown ^ 2) 0 5 q11EdgeS001G015082P08AtanH1 q11EdgeS001G015082P08AtanH0 q11EdgeS001G015082P08AtanH1_exact hBridge33
theorem q11EdgeS001G015082P08AtanP0_exact : (q11EdgeS001G015082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5825cdcc61cd040b : q11EdgeS001G015082P08AtanP1 = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanP1_exact : (q11EdgeS001G015082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P08AtanP1 = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5825cdcc61cd040b
  have hBridge2 : q11EdgeS001G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge10 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8638836659911436405625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08AtanP0 * (q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8638836659911436405625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8638836659911436405625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P08AtanP0 * (q11EdgeS001G015082P08AtanDown ^ 2)) = q11EdgeS001G015082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08AtanDown ^ 2) 0 q11EdgeS001G015082P08AtanP0 q11EdgeS001G015082P08AtanP1 q11EdgeS001G015082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5904a080d25fd86d : q11EdgeS001G015082P08AtanP2 = N3.frac (74629498836629782748351603935248619531640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanP2_exact : (q11EdgeS001G015082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P08AtanP2 = N3.frac (74629498836629782748351603935248619531640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5904a080d25fd86d
  have hBridge2 : q11EdgeS001G015082P08AtanP1 = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5825cdcc61cd040b
  have hBridge3 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge10 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8638836659911436405625 : Int) * (8638836659911436405625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74629498836629782748351603935248619531640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08AtanP1 * (q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (74629498836629782748351603935248619531640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74629498836629782748351603935248619531640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74629498836629782748351603935248619531640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P08AtanP1 * (q11EdgeS001G015082P08AtanDown ^ 2)) = q11EdgeS001G015082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08AtanDown ^ 2) 1 q11EdgeS001G015082P08AtanP1 q11EdgeS001G015082P08AtanP2 q11EdgeS001G015082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1f511689c7918e05 : q11EdgeS001G015082P08AtanP3 = N3.frac (644712050460695261390918576174256656473527048690333577209228515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanP3_exact : (q11EdgeS001G015082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P08AtanP3 = N3.frac (644712050460695261390918576174256656473527048690333577209228515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f511689c7918e05
  have hBridge2 : q11EdgeS001G015082P08AtanP2 = N3.frac (74629498836629782748351603935248619531640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5904a080d25fd86d
  have hBridge3 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge10 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74629498836629782748351603935248619531640625 : Int) * (8638836659911436405625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (644712050460695261390918576174256656473527048690333577209228515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08AtanP2 * (q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (644712050460695261390918576174256656473527048690333577209228515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (644712050460695261390918576174256656473527048690333577209228515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (644712050460695261390918576174256656473527048690333577209228515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P08AtanP2 * (q11EdgeS001G015082P08AtanDown ^ 2)) = q11EdgeS001G015082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08AtanDown ^ 2) 2 q11EdgeS001G015082P08AtanP2 q11EdgeS001G015082P08AtanP3 q11EdgeS001G015082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26e38f5e394f3870 : q11EdgeS001G015082P08AtanP4 = N3.frac (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanP4_exact : (q11EdgeS001G015082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P08AtanP4 = N3.frac (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26e38f5e394f3870
  have hBridge2 : q11EdgeS001G015082P08AtanP3 = N3.frac (644712050460695261390918576174256656473527048690333577209228515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f511689c7918e05
  have hBridge3 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge10 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (644712050460695261390918576174256656473527048690333577209228515625 : Int) * (8638836659911436405625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08AtanP3 * (q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P08AtanP3 * (q11EdgeS001G015082P08AtanDown ^ 2)) = q11EdgeS001G015082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08AtanDown ^ 2) 3 q11EdgeS001G015082P08AtanP3 q11EdgeS001G015082P08AtanP4 q11EdgeS001G015082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6275254b4797fb0e : q11EdgeS001G015082P08AtanP5 = N3.frac (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanP5_exact : (q11EdgeS001G015082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P08AtanP5 = N3.frac (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6275254b4797fb0e
  have hBridge2 : q11EdgeS001G015082P08AtanP4 = N3.frac (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26e38f5e394f3870
  have hBridge3 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge10 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5569562096606526096666474439918861041103582381886593526958222213183231953735504150390625 : Int) * (8638836659911436405625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08AtanP4 * (q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P08AtanP4 * (q11EdgeS001G015082P08AtanDown ^ 2)) = q11EdgeS001G015082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08AtanDown ^ 2) 4 q11EdgeS001G015082P08AtanP4 q11EdgeS001G015082P08AtanP5 q11EdgeS001G015082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21cee616cdea095b : q11EdgeS001G015082P08AtanP6 = N3.frac (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanP6_exact : (q11EdgeS001G015082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P08AtanP6 = N3.frac (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21cee616cdea095b
  have hBridge2 : q11EdgeS001G015082P08AtanP5 = N3.frac (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6275254b4797fb0e
  have hBridge3 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92945342325 : Int) * (92945342325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8638836659911436405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P08AtanDown ^ 2) = (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanDown) := pow_two q11EdgeS001G015082P08AtanDown
  have hBridge10 : (q11EdgeS001G015082P08AtanDown ^ 2) = N3.frac (8638836659911436405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48114537219817658800758808243321002505373115020815736250776587727301610879554222665674514614701175689697265625 : Int) * (8638836659911436405625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P08AtanP5 * (q11EdgeS001G015082P08AtanDown ^ 2)) = N3.frac (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P08AtanP5 * (q11EdgeS001G015082P08AtanDown ^ 2)) = q11EdgeS001G015082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P08AtanDown ^ 2) 5 q11EdgeS001G015082P08AtanP5 q11EdgeS001G015082P08AtanP6 q11EdgeS001G015082P08AtanP5_exact hBridge19
def q11EdgeS001G015082P08AtanSeries : QI := ⟨((26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Rat) / (91 * 2 ^ 520)), ((26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS001G015082P08AtanShifted : QI := ⟨((26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Rat) / (91 * 2 ^ 520)), ((26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS001G015082P08AtanPositive : QI := ⟨((44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493 : Rat) / (8678436279296875 * 2 ^ 520)), ((44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS001G015082P08AtanValue : QI := ⟨((817191965739 : Rat) / 549755813888), ((204297991435 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6fbae8c565e58049 : q11EdgeS001G015082P08AtanSeries.lo = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49612df8e1905bec : q11EdgeS001G015082P08AtanSeries.hi = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanSeries_exact : atser q11EdgeS001G015082P08AtanRatio = q11EdgeS001G015082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P08AtanRatio q11EdgeS001G015082P08AtanDown q11EdgeS001G015082P08AtanUp q11EdgeS001G015082P08AtanH0 q11EdgeS001G015082P08AtanP6 q11EdgeS001G015082P08AtanSeries
    q11EdgeS001G015082P08AtanDown_exact q11EdgeS001G015082P08AtanUp_exact q11EdgeS001G015082P08AtanH0_exact q11EdgeS001G015082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P08AtanDown = N3.frac (92945342325) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P08AtanUp = N3.frac (46472671163) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082P08AtanH0 = N3.frac (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f9113493d9e394a
  have hBridge7 : q11EdgeS001G015082P08AtanP6 = N3.frac (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21cee616cdea095b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92945342325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92945342325 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (92945342325 : Int) * (18032877111449944891854177375813575387624643667014286660272647077541647262142069212496546650772562881877162132434428215507 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (1676071936228372305075771620176262939784967074236786184304722160456019224224193635739334696336388082773661372998644916105936988433775 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanH0) = N3.frac (1676071936228372305075771620176262939784967074236786184304722160456019224224193635739334696336388082773661372998644916105936988433775) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92945342325 : Int) * (415653628009234073005490057124819124555899225451415422111365994981388477949120520242810993324205062545146118247389853000640869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38633068743946469176549314963850118785554867107784159063925286676909384086791720686650159894791529246756641727648578924875994026660919189453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanP6) = N3.frac (38633068743946469176549314963850118785554867107784159063925286676909384086791720686650159894791529246756641727648578924875994026660919189453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38633068743946469176549314963850118785554867107784159063925286676909384086791720686650159894791529246756641727648578924875994026660919189453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38633068743946469176549314963850118785554867107784159063925286676909384086791720686650159894791529246756641727648578924875994026660919189453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanP6) / (13 : Rat)) = N3.frac (38633068743946469176549314963850118785554867107784159063925286676909384086791720686650159894791529246756641727648578924875994026660919189453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((1676071936228372305075771620176262939784967074236786184304722160456019224224193635739334696336388082773661372998644916105936988433775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38633068743946469176549314963850118785554867107784159063925286676909384086791720686650159894791529246756641727648578924875994026660919189453125 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanH0) - ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanP6) / (13 : Rat))) = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((1676071936228372305075771620176262939784967074236786184304722160456019224224193635739334696336388082773661372998644916105936988433775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38633068743946469176549314963850118785554867107784159063925286676909384086791720686650159894791529246756641727648578924875994026660919189453125 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (26341206310093795552698543415330987900110266225831829082192119132641877642117401926236472668602890235414373187181030102682593259987880190386234555483099599075 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanH0) + ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanP6) / (13 : Rat))) = N3.frac (26341206310093795552698543415330987900110266225831829082192119132641877642117401926236472668602890235414373187181030102682593259987880190386234555483099599075) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46472671163 : Int) * 1099511627776 - (92945342325 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082P08AtanUp - q11EdgeS001G015082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((26341206310093795552698543415330987900110266225831829082192119132641877642117401926236472668602890235414373187181030102682593259987880190386234555483099599075 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanH0) + ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P08AtanUp - q11EdgeS001G015082P08AtanDown)) = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P08AtanSeries.lo = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fbae8c565e58049
  have hBridge52 : q11EdgeS001G015082P08AtanSeries.hi = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49612df8e1905bec
  have hInt53 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanH0) - ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanP6) / (13 : Rat))) = q11EdgeS001G015082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanH0) + ((q11EdgeS001G015082P08AtanDown * q11EdgeS001G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P08AtanUp - q11EdgeS001G015082P08AtanDown)) = q11EdgeS001G015082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ad9f98a65e49ce6 : q11EdgeS001G015082P08AtanShifted.lo = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e69f5cf972d101a : q11EdgeS001G015082P08AtanShifted.hi = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanShifted_exact : atanS q11EdgeS001G015082P08AtanReduced = q11EdgeS001G015082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P08AtanReduced q11EdgeS001G015082P08AtanRatio q11EdgeS001G015082P08AtanIndex q11EdgeS001G015082P08AtanSeries q11EdgeS001G015082P08AtanShifted
    q11EdgeS001G015082P08AtanIndex_exact q11EdgeS001G015082P08AtanRatio_exact q11EdgeS001G015082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P08AtanSeries.lo = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fbae8c565e58049
  have hBridge5 : q11EdgeS001G015082P08AtanSeries.hi = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49612df8e1905bec
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt8 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt9 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P08AtanSeries.lo) = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt13 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt14 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P08AtanSeries.hi) = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P08AtanShifted.lo = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ad9f98a65e49ce6
  have hBridge17 : q11EdgeS001G015082P08AtanShifted.hi = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e69f5cf972d101a
  have hInt18 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt19 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt20 : (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P08AtanSeries.lo) = q11EdgeS001G015082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt23 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt24 : (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P08AtanSeries.hi) = q11EdgeS001G015082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d257210146b7ef67 : q11EdgeS001G015082P08AtanPositive.lo = N3.frac (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f29065c7c23b58c : q11EdgeS001G015082P08AtanPositive.hi = N3.frac (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P08AtanPositive_exact : atanP q11EdgeS001G015082P08AtanMagnitude = q11EdgeS001G015082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P08AtanMagnitude q11EdgeS001G015082P08AtanReduced q11EdgeS001G015082P08AtanShifted q11EdgeS001G015082P08AtanPositive
    q11EdgeS001G015082P08AtanReduced_exact q11EdgeS001G015082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P08AtanMagnitude = N3.frac (5769298624608081209191) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (5769298624608081209191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5281600793958081209190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P08AtanShifted.lo = N3.frac (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ad9f98a65e49ce6
  have hBridge24 : q11EdgeS001G015082P08AtanShifted.hi = N3.frac (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e69f5cf972d101a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (26341206310377874670777298708386713248021444359654951513174631507370060925443310754469071340033838090793150956556574353414641262671365956173049789445972005091 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493 : Int) * 100000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P08AtanShifted.hi) = N3.frac (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (26341206310093254689736128164762516209700772324168831314052610154414982688103925194859257584513277133175846105771575509698406179882931926469861302614447255325 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851 : Int) * 200000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P08AtanShifted.lo) = N3.frac (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P08AtanPositive.lo = N3.frac (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d257210146b7ef67
  have hBridge46 : q11EdgeS001G015082P08AtanPositive.hi = N3.frac (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f29065c7c23b58c
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P08AtanShifted.hi) = q11EdgeS001G015082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P08AtanShifted.lo) = q11EdgeS001G015082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P08AtanValue_exact : atanI q11EdgeS001G015082P08AtanArgument = q11EdgeS001G015082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P08AtanArgument q11EdgeS001G015082P08AtanMagnitude q11EdgeS001G015082P08AtanPositive q11EdgeS001G015082P08AtanValue
    q11EdgeS001G015082P08AtanMagnitude_exact q11EdgeS001G015082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P08AtanArgument = N3.frac (5769298624608081209191) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (5769298624608081209191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5769298624608081209191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P08AtanPositive.lo = N3.frac (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d257210146b7ef67
  have hBridge10 : q11EdgeS001G015082P08AtanPositive.hi = N3.frac (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f29065c7c23b58c
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1634383931478 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18462709625181811187728355276186467659914215338003536720127390598364372620010404722550790566060453249958694473262031802273884674427488155642327514426819862627401502522605568 rfl
  have hInt13 : (44278559289601815797131199819136043021840134912545876016446498873466430412170976268382029213344077089055827491737085160978443969047761063321495596045046198330877946011812493 : Int) * 1099511627776 < ((1634383931478 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11325144906673079829391670964944684625257227280988352864170560851310444927272133726886967274105274580114374352298764843909992360140068921142962086636501737372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P08AtanPositive.lo) = N3.frac (1634383931478) 1099511627776 := root129_rdn_cert (1634383931478 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1634383931480 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18519423381110026687109280734772617082701909773325888461641616373195413171140761060427963874960111515740347602817848120146668335349769040062320023106729815210893466849509375 rfl
  have hInt17 : (44278559289628959273865638907128130457417437317643564420153127471082404859228378497364432475457984684640237889174703393226137030268883416389526309994388953289351207981972851 : Int) * 1099511627776 ≤ (1634383931480 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11268431150744864330010745506358535202469532845666001122656335076479404376141777389009793965205616314332721222742948526037208699217788036722969577956591784789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS001G015082P08AtanPositive.hi) = N3.frac (1634383931480) 1099511627776 := root129_rup_cert (1634383931480 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P08AtanValue.lo = N3.frac (817191965739) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G015082P08AtanValue.hi = N3.frac (204297991435) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634383931478 : Int) * 549755813888 = (817191965739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P08AtanPositive.lo) = q11EdgeS001G015082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634383931480 : Int) * 137438953472 = (204297991435 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P08AtanPositive.hi) = q11EdgeS001G015082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P08 : EV := ⟨⟨((-230951865613 : Rat) / 274877906944), ((-461903730211 : Rat) / 549755813888)⟩, ⟨((318551077949 : Rat) / 2199023255552), ((318551081471 : Rat) / 2199023255552)⟩, ⟨((817191965739 : Rat) / 549755813888), ((204297991435 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G015082P08AtU_exact : edge q11EdgeS001G015082P08U q11EdgeS001G015082Y = q11EdgeS001G015082P08 := by
  refine q11Edge082_exact q11EdgeS001G015082P08U q11EdgeS001G015082Y q11EdgeS001G015082P08LogArgument q11EdgeS001G015082P08AtanArgument q11EdgeS001G015082P08LogValue q11EdgeS001G015082P08AtanValue q11EdgeS001G015082P08
    q11EdgeS001G015082P08LogArgument_exact q11EdgeS001G015082P08AtanArgument_exact q11EdgeS001G015082P08LogValue_exact q11EdgeS001G015082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P08U = N3.frac (5769298624608081209191) (5009071115120639045000) := rfl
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
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (5769298624608081209191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5769298624608081209191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P08LogValue.lo = N3.frac (318551077949) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082P08LogValue.hi = N3.frac (318551081471) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318551077949 : Int) * (2199023255552 : Int) = (318551077949 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.lo) = N3.frac (318551077949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318551081471 : Int) * (2199023255552 : Int) = (318551081471 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.hi) = N3.frac (318551081471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P08AtanValue.lo = N3.frac (817191965739) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G015082P08AtanValue.hi = N3.frac (204297991435) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318551077949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880472177603 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880472177603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5769298624608081209191 : Int) * (-1880472177603 : Int) * (11015063870864074645962584227840000 : Int) = (-10849005547858751313878865147949173 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10849005547858751313878865147949173) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (817191965739 : Int) * (4302759324556279158579134464 : Int) = (622723045180499100156796875 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.lo) = N3.frac (622723045180499100156796875) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10849005547858751313878865147949173 : Int) * 4302759324556279158579134464 + (622723045180499100156796875 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (-9254834552196673617477465147949173 : Int) * 11015063870864074645962584227840000 * 4302759324556279158579134464 := rfl
  have hBridge57 : ((q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.lo)) = N3.frac (-9254834552196673617477465147949173) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318551081471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880472174081 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880472174081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5769298624608081209191 : Int) * (-1880472174081 : Int) * (11015063870864074645962584227840000 : Int) = (-10849005527539281558009203129178471 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10849005527539281558009203129178471) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075689831139069789644783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (204297991435 : Int) * (1075689831139069789644783616 : Int) = (155680761295315282004296875 : Int) * 1001814223024127809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.hi) = N3.frac (155680761295315282004296875) (1075689831139069789644783616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075689831139069789644783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10849005527539281558009203129178471 : Int) * 1075689831139069789644783616 + (155680761295315282004296875 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (-9254834531875253070285203129178471 : Int) * 11015063870864074645962584227840000 * 1075689831139069789644783616 := rfl
  have hBridge77 : ((q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.hi)) = N3.frac (-9254834531875253070285203129178471) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-923807462452 : Int) * 11015063870864074645962584227840000 ≤ (-9254834552196673617477465147949173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6312769650563154637284339720650752 rfl
  have hInt80 : (-9254834552196673617477465147949173 : Int) * 1099511627776 < ((-923807462452 : Int)+1) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4702294220300920008678244507189247 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.lo))) = N3.frac (-923807462452) 1099511627776 := root129_rdn_cert (-923807462452 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-923807460422 : Int)-1) * 11015063870864074645962584227840000 < (-9254834531875253070285203129178471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386360231372336669275363951509503 rfl
  have hInt84 : (-9254834531875253070285203129178471 : Int) * 1099511627776 ≤ (-923807460422 : Int) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10628703639491737976687220276330496 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.hi))) = N3.frac (-923807460422) 1099511627776 := root129_rup_cert (-923807460422 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P08.g.lo = N3.frac (-230951865613) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-923807462452 : Int) * 274877906944 = (-230951865613 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.lo))) = q11EdgeS001G015082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P08.g.hi = N3.frac (-461903730211) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-923807460422 : Int) * 549755813888 = (-461903730211 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P08AtanValue.hi))) = q11EdgeS001G015082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P08.l.lo = N3.frac (318551077949) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318551077949 : Int) * 2199023255552 = (318551077949 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.lo) = q11EdgeS001G015082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P08.l.hi = N3.frac (318551081471) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318551081471 : Int) * 2199023255552 = (318551081471 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P08LogValue.hi) = q11EdgeS001G015082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P08.a.lo = N3.frac (817191965739) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817191965739 : Int) * 549755813888 = (817191965739 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G015082P08AtanValue.lo = q11EdgeS001G015082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P08.a.hi = N3.frac (204297991435) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204297991435 : Int) * 137438953472 = (204297991435 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G015082P08AtanValue.hi = q11EdgeS001G015082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P08_exact : edge (q11EdgeS001G015082X - pinnedEdge 8) q11EdgeS001G015082Y = q11EdgeS001G015082P08 := by
  rw [q11EdgeS001G015082P08U_exact]
  exact q11EdgeS001G015082P08AtU_exact

end Li2Lean.P0.Q11Data
end
