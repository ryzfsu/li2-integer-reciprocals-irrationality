/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082P05U : Rat := ((951246685142282934533 : Rat) / 630733822529962022500)
def q11EdgeS003G004082P05LogArgument : Rat := ((923663217700040216003577229669321963928089 : Rat) / 397825154883257628213409735292290506250000)
def q11EdgeS003G004082P05AtanArgument : Rat := ((951246685142282934533 : Rat) / 137087423587500000000)
theorem q11EdgeS003G004082P05U_exact : q11EdgeS003G004082X - pinnedEdge 5 = q11EdgeS003G004082P05U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (28 : Int) * 1261467645059924045000) * (630733822529962022500 : Int) = (951246685142282934533 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 5) = N3.frac (951246685142282934533) (630733822529962022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P05U = N3.frac (951246685142282934533) (630733822529962022500) := rfl
  have hInt9 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (951246685142282934533 : Int) * 630733822529962022500 = (951246685142282934533 : Int) * 630733822529962022500 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 5) = q11EdgeS003G004082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P05LogArgument_exact : q11EdgeS003G004082P05U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P05LogArgument := by
  have hBridge1 : q11EdgeS003G004082P05U = N3.frac (951246685142282934533) (630733822529962022500) := rfl
  have hInt2 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951246685142282934533 : Int) * (951246685142282934533 : Int) * (397825154883257628213409735292290506250000 : Int) = (904870255994181564633420979669321963928089 : Int) * 630733822529962022500 * 630733822529962022500 := rfl
  have hBridge6 : (q11EdgeS003G004082P05U * q11EdgeS003G004082P05U) = N3.frac (904870255994181564633420979669321963928089) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05U ^ 2) = (q11EdgeS003G004082P05U * q11EdgeS003G004082P05U) := pow_two q11EdgeS003G004082P05U
  have hBridge8 : (q11EdgeS003G004082P05U ^ 2) = N3.frac (904870255994181564633420979669321963928089) (397825154883257628213409735292290506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((904870255994181564633420979669321963928089 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 397825154883257628213409735292290506250000) * (397825154883257628213409735292290506250000 : Int) = (923663217700040216003577229669321963928089 : Int) * 397825154883257628213409735292290506250000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P05U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (923663217700040216003577229669321963928089) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P05LogArgument = N3.frac (923663217700040216003577229669321963928089) (397825154883257628213409735292290506250000) := rfl
  have hInt23 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (923663217700040216003577229669321963928089 : Int) * 397825154883257628213409735292290506250000 = (923663217700040216003577229669321963928089 : Int) * 397825154883257628213409735292290506250000 := rfl
  have hBridge26 : ((q11EdgeS003G004082P05U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P05AtanArgument_exact : q11EdgeS003G004082P05U / q11EdgeS003G004082Y = q11EdgeS003G004082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P05U = N3.frac (951246685142282934533) (630733822529962022500) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (951246685142282934533 : Int) * 252293529011984809 * (137087423587500000000 : Int) = (951246685142282934533 : Int) * 630733822529962022500 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P05U / q11EdgeS003G004082Y) = N3.frac (951246685142282934533) (137087423587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P05AtanArgument = N3.frac (951246685142282934533) (137087423587500000000) := rfl
  have hInt10 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (951246685142282934533 : Int) * 137087423587500000000 = (951246685142282934533 : Int) * 137087423587500000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P05U / q11EdgeS003G004082Y) = q11EdgeS003G004082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P05LogK : Int := 1
def q11EdgeS003G004082P05LogDown : Rat := ((638206530899 : Rat) / 549755813888)
def q11EdgeS003G004082P05LogUp : Rat := ((1276413061799 : Rat) / 1099511627776)
def q11EdgeS003G004082P05LogY : Rat := ((88450717011 : Rat) / 1187962344787)
theorem q11EdgeS003G004082P05LogK_exact : logRed q11EdgeS003G004082P05LogArgument = q11EdgeS003G004082P05LogK := by
  have hBridge1 : q11EdgeS003G004082P05LogArgument = N3.frac (923663217700040216003577229669321963928089) (397825154883257628213409735292290506250000) := rfl
  have hInt2 : (397825154883257628213409735292290506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (155266749452422795403485083825603320634809 : Int) * 923663217700040216003577229669321963928089 + (-360495518296563972420849632383545741316513 : Int) * 397825154883257628213409735292290506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P05LogArgument.num = (923663217700040216003577229669321963928089 : Int) ∧ q11EdgeS003G004082P05LogArgument.den = (397825154883257628213409735292290506250000 : Nat) := N3.canonical hInt2 (155266749452422795403485083825603320634809) (-360495518296563972420849632383545741316513) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 923663217700040216003577229669321963928089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (923663217700040216003577229669321963928089 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 923663217700040216003577229669321963928089 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397825154883257628213409735292290506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397825154883257628213409735292290506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397825154883257628213409735292290506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (795650309766515256426819470584581012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (923663217700040216003577229669321963928089 : Int) * 1 * (795650309766515256426819470584581012500000 : Int) = (923663217700040216003577229669321963928089 : Int) * 397825154883257628213409735292290506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P05LogArgument / pow2z (1 : Int)) = N3.frac (923663217700040216003577229669321963928089) (795650309766515256426819470584581012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (795650309766515256426819470584581012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795650309766515256426819470584581012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (923663217700040216003577229669321963928089 : Int) * 3 ≤ (4 : Int) * 795650309766515256426819470584581012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411611585965940377696546193330358158215733 rfl
  have hBridge42 : (q11EdgeS003G004082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (795650309766515256426819470584581012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795650309766515256426819470584581012499999 rfl
  have hInt45 : (2 : Int) * 795650309766515256426819470584581012500000 ≤ (923663217700040216003577229669321963928089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1179689033567090135157092747838803866784267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 923663217700040216003577229669321963928089 : Int) - (Nat.log2 397825154883257628213409735292290506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G004082P05LogDown_exact : rdn (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK) = q11EdgeS003G004082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogArgument = N3.frac (923663217700040216003577229669321963928089) (397825154883257628213409735292290506250000) := rfl
  have hInt10 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795650309766515256426819470584581012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (923663217700040216003577229669321963928089 : Int) * 1 * (795650309766515256426819470584581012500000 : Int) = (923663217700040216003577229669321963928089 : Int) * 397825154883257628213409735292290506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK) = N3.frac (923663217700040216003577229669321963928089) (795650309766515256426819470584581012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795650309766515256426819470584581012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276413061798 : Int) * 795650309766515256426819470584581012500000 ≤ (923663217700040216003577229669321963928089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584191846120107660778347674702380924000064 rfl
  have hInt18 : (923663217700040216003577229669321963928089 : Int) * 1099511627776 < ((1276413061798 : Int)+1) * 795650309766515256426819470584581012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211458463646407595648471795882200088499935 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK)) = N3.frac (1276413061798) 1099511627776 := root129_rdn_cert (1276413061798 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P05LogDown = N3.frac (638206530899) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276413061798 : Int) * 549755813888 = (638206530899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK)) = q11EdgeS003G004082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P05LogUp_exact : rup (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK) = q11EdgeS003G004082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogArgument = N3.frac (923663217700040216003577229669321963928089) (397825154883257628213409735292290506250000) := rfl
  have hInt10 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795650309766515256426819470584581012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (923663217700040216003577229669321963928089 : Int) * 1 * (795650309766515256426819470584581012500000 : Int) = (923663217700040216003577229669321963928089 : Int) * 397825154883257628213409735292290506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK) = N3.frac (923663217700040216003577229669321963928089) (795650309766515256426819470584581012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795650309766515256426819470584581012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276413061799 : Int)-1) * 795650309766515256426819470584581012500000 < (923663217700040216003577229669321963928089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584191846120107660778347674702380924000063 rfl
  have hInt18 : (923663217700040216003577229669321963928089 : Int) * 1099511627776 ≤ (1276413061799 : Int) * 795650309766515256426819470584581012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211458463646407595648471795882200088499936 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK)) = N3.frac (1276413061799) 1099511627776 := root129_rup_cert (1276413061799 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P05LogUp = N3.frac (1276413061799) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276413061799 : Int) * 1099511627776 = (1276413061799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P05LogArgument / pow2z q11EdgeS003G004082P05LogK)) = q11EdgeS003G004082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P05LogY_exact : logCoordinate q11EdgeS003G004082P05LogDown = q11EdgeS003G004082P05LogY := by
  have hBridge1 : q11EdgeS003G004082P05LogDown = N3.frac (638206530899) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638206530899 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88450717011 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P05LogDown - (1 : Rat)) = N3.frac (88450717011) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638206530899 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1187962344787 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P05LogDown + (1 : Rat)) = N3.frac (1187962344787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88450717011 : Int) * 549755813888 * (1187962344787 : Int) = (88450717011 : Int) * 549755813888 * (1187962344787 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P05LogDown - (1 : Rat)) / (q11EdgeS003G004082P05LogDown + (1 : Rat))) = N3.frac (88450717011) (1187962344787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P05LogDown = ((q11EdgeS003G004082P05LogDown - (1 : Rat)) / (q11EdgeS003G004082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P05LogDown = N3.frac (88450717011) (1187962344787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt23 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88450717011 : Int) * 1187962344787 = (88450717011 : Int) * 1187962344787 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P05LogDown = q11EdgeS003G004082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P05LogH0 : Rat := ((2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748 : Rat) / 2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865)
def q11EdgeS003G004082P05LogH1 : Rat := ((1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369 : Rat) / 4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755)
def q11EdgeS003G004082P05LogH2 : Rat := ((217285377837928915160576398016145641903718461861229516775620954380902076768 : Rat) / 1082123376312802241479139132899789091655409710977292248023975010874195337465)
def q11EdgeS003G004082P05LogH3 : Rat := ((22002923181850554607716317004809112949939683481255 : Rat) / 153356230402288501686364524032391902229589913434397)
def q11EdgeS003G004082P05LogH4 : Rat := ((15594211623007937769796148 : Rat) / 139714198730550879541461531)
def q11EdgeS003G004082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P05LogP1 : Rat := ((7823529339760004774121 : Rat) / 1411254532631827066075369)
def q11EdgeS003G004082P05LogP2 : Rat := ((61207611330085616217809030128724712231322641 : Rat) / 1991639355873876645277461351070024704280388486161)
def q11EdgeS003G004082P05LogP3 : Rat := ((478859543057551708685330840636419779076580345111621388674278173561 : Rat) / 2810710068344940886958802942596854783520544703837122722140194833439468409)
def q11EdgeS003G004082P05LogP4 : Rat := ((3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881 : Rat) / 3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921)
def q11EdgeS003G004082P05LogP5 : Rat := ((29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601 : Rat) / 5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849)
def q11EdgeS003G004082P05LogP6 : Rat := ((229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721 : Rat) / 7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281)
theorem q11EdgeS003G004082P05LogH6_exact : hsum (q11EdgeS003G004082P05LogY ^ 2) 6 0 = q11EdgeS003G004082P05LogH6 := by
  have hBridge1 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt2 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge6 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge8 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P05LogH5_exact : hsum (q11EdgeS003G004082P05LogY ^ 2) 5 1 = q11EdgeS003G004082P05LogH5 := by
  have hBridge1 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt2 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge6 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge8 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823529339760004774121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411254532631827066075369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH6)) = q11EdgeS003G004082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 5 0 q11EdgeS003G004082P05LogH6 q11EdgeS003G004082P05LogH5 q11EdgeS003G004082P05LogH6_exact hBridge32
theorem q11EdgeS003G004082P05LogH4_exact : hsum (q11EdgeS003G004082P05LogY ^ 2) 4 2 = q11EdgeS003G004082P05LogH4 := by
  have hBridge1 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt2 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge6 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge8 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogH4 = N3.frac (15594211623007937769796148) (139714198730550879541461531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15523799858950097726829059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823529339760004774121 : Int) * (1 : Int) * (15523799858950097726829059 : Int) = (7823529339760004774121 : Int) * 1411254532631827066075369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH5) = N3.frac (7823529339760004774121) (15523799858950097726829059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15523799858950097726829059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139714198730550879541461531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15523799858950097726829059 + (7823529339760004774121 : Int) * 9) * (139714198730550879541461531 : Int) = (15594211623007937769796148 : Int) * 9 * 15523799858950097726829059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH5)) = N3.frac (15594211623007937769796148) (139714198730550879541461531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139714198730550879541461531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139714198730550879541461531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15594211623007937769796148 : Int) * 139714198730550879541461531 = (15594211623007937769796148 : Int) * 139714198730550879541461531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH5)) = q11EdgeS003G004082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 4 1 q11EdgeS003G004082P05LogH5 q11EdgeS003G004082P05LogH4 q11EdgeS003G004082P05LogH5_exact hBridge32
theorem q11EdgeS003G004082P05LogH3_exact : hsum (q11EdgeS003G004082P05LogY ^ 2) 3 3 = q11EdgeS003G004082P05LogH3 := by
  have hBridge1 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt2 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge6 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge8 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogH3 = N3.frac (22002923181850554607716317004809112949939683481255) (153356230402288501686364524032391902229589913434397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P05LogH4 = N3.frac (15594211623007937769796148) (139714198730550879541461531) := rfl
  have hInt19 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139714198730550879541461531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21908032914612643098052074861770271747084273347771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823529339760004774121 : Int) * (15594211623007937769796148 : Int) * (21908032914612643098052074861770271747084273347771 : Int) = (13555752462558787094891734719834457550772876212 : Int) * 1411254532631827066075369 * 139714198730550879541461531 := rfl
  have hBridge23 : ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH4) = N3.frac (13555752462558787094891734719834457550772876212) (21908032914612643098052074861770271747084273347771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21908032914612643098052074861770271747084273347771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153356230402288501686364524032391902229589913434397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21908032914612643098052074861770271747084273347771 + (13555752462558787094891734719834457550772876212 : Int) * 7) * (153356230402288501686364524032391902229589913434397 : Int) = (22002923181850554607716317004809112949939683481255 : Int) * 7 * 21908032914612643098052074861770271747084273347771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH4)) = N3.frac (22002923181850554607716317004809112949939683481255) (153356230402288501686364524032391902229589913434397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153356230402288501686364524032391902229589913434397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153356230402288501686364524032391902229589913434397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22002923181850554607716317004809112949939683481255 : Int) * 153356230402288501686364524032391902229589913434397 = (22002923181850554607716317004809112949939683481255 : Int) * 153356230402288501686364524032391902229589913434397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH4)) = q11EdgeS003G004082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 3 2 q11EdgeS003G004082P05LogH4 q11EdgeS003G004082P05LogH3 q11EdgeS003G004082P05LogH4_exact hBridge32
theorem q11EdgeS003G004082P05LogH2_exact : hsum (q11EdgeS003G004082P05LogY ^ 2) 2 4 = q11EdgeS003G004082P05LogH2 := by
  have hBridge1 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt2 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge6 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge8 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogH2 = N3.frac (217285377837928915160576398016145641903718461861229516775620954380902076768) (1082123376312802241479139132899789091655409710977292248023975010874195337465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P05LogH3 = N3.frac (22002923181850554607716317004809112949939683481255) (153356230402288501686364524032391902229589913434397) := rfl
  have hInt19 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153356230402288501686364524032391902229589913434397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216424675262560448295827826579957818331081942195458449604795002174839067493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823529339760004774121 : Int) * (22002923181850554607716317004809112949939683481255 : Int) * (216424675262560448295827826579957818331081942195458449604795002174839067493 : Int) = (172140515073693372949714287237564714527303933154213434165190441212601855 : Int) * 1411254532631827066075369 * 153356230402288501686364524032391902229589913434397 := rfl
  have hBridge23 : ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH3) = N3.frac (172140515073693372949714287237564714527303933154213434165190441212601855) (216424675262560448295827826579957818331081942195458449604795002174839067493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216424675262560448295827826579957818331081942195458449604795002174839067493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1082123376312802241479139132899789091655409710977292248023975010874195337465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216424675262560448295827826579957818331081942195458449604795002174839067493 + (172140515073693372949714287237564714527303933154213434165190441212601855 : Int) * 5) * (1082123376312802241479139132899789091655409710977292248023975010874195337465 : Int) = (217285377837928915160576398016145641903718461861229516775620954380902076768 : Int) * 5 * 216424675262560448295827826579957818331081942195458449604795002174839067493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH3)) = N3.frac (217285377837928915160576398016145641903718461861229516775620954380902076768) (1082123376312802241479139132899789091655409710977292248023975010874195337465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1082123376312802241479139132899789091655409710977292248023975010874195337465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1082123376312802241479139132899789091655409710977292248023975010874195337465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217285377837928915160576398016145641903718461861229516775620954380902076768 : Int) * 1082123376312802241479139132899789091655409710977292248023975010874195337465 = (217285377837928915160576398016145641903718461861229516775620954380902076768 : Int) * 1082123376312802241479139132899789091655409710977292248023975010874195337465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH3)) = q11EdgeS003G004082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 2 3 q11EdgeS003G004082P05LogH3 q11EdgeS003G004082P05LogH2 q11EdgeS003G004082P05LogH3_exact hBridge32
theorem q11EdgeS003G004082P05LogH1_exact : hsum (q11EdgeS003G004082P05LogY ^ 2) 1 5 = q11EdgeS003G004082P05LogH1 := by
  have hBridge1 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt2 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge6 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge8 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogH1 = N3.frac (1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369) (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P05LogH2 = N3.frac (217285377837928915160576398016145641903718461861229516775620954380902076768) (1082123376312802241479139132899789091655409710977292248023975010874195337465) := rfl
  have hInt19 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1082123376312802241479139132899789091655409710977292248023975010874195337465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527151519688298450894483779984685228126759388040480638875969906951137420070030549155968056079399585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823529339760004774121 : Int) * (217285377837928915160576398016145641903718461861229516775620954380902076768 : Int) * (1527151519688298450894483779984685228126759388040480638875969906951137420070030549155968056079399585 : Int) = (1699938528615875179258722650543325262949153760653355773143684508686561762554250224602283641720928 : Int) * 1411254532631827066075369 * 1082123376312802241479139132899789091655409710977292248023975010874195337465 := rfl
  have hBridge23 : ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH2) = N3.frac (1699938528615875179258722650543325262949153760653355773143684508686561762554250224602283641720928) (1527151519688298450894483779984685228126759388040480638875969906951137420070030549155968056079399585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1527151519688298450894483779984685228126759388040480638875969906951137420070030549155968056079399585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1527151519688298450894483779984685228126759388040480638875969906951137420070030549155968056079399585 + (1699938528615875179258722650543325262949153760653355773143684508686561762554250224602283641720928 : Int) * 3) * (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 : Int) = (1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369 : Int) * 3 * 1527151519688298450894483779984685228126759388040480638875969906951137420070030549155968056079399585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH2)) = N3.frac (1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369) (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369 : Int) * 4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 = (1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369 : Int) * 4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH2)) = q11EdgeS003G004082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 1 4 q11EdgeS003G004082P05LogH2 q11EdgeS003G004082P05LogH1 q11EdgeS003G004082P05LogH2_exact hBridge32
theorem q11EdgeS003G004082P05LogH0_exact : hsum (q11EdgeS003G004082P05LogY ^ 2) 0 6 = q11EdgeS003G004082P05LogH0 := by
  have hBridge1 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt2 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge6 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge8 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P05LogH0 = N3.frac (2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748) (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P05LogH1 = N3.frac (1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369) (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755) := rfl
  have hInt19 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823529339760004774121 : Int) * (1532251335274146076432259947936315203915606849322440706195400960477197105357693299829774907004562369 : Int) * (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) = (3995871092467908589033716725728144208224804107436135324757846837323527475502762085003512141987637835558373431656100550883 : Int) * 1411254532631827066075369 * 4581454559064895352683451339954055684380278164121441916627909720853412260210091647467904168238198755 := rfl
  have hBridge23 : ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH1) = N3.frac (3995871092467908589033716725728144208224804107436135324757846837323527475502762085003512141987637835558373431656100550883) (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 + (3995871092467908589033716725728144208224804107436135324757846837323527475502762085003512141987637835558373431656100550883 : Int) * 1) * (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) = (2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748 : Int) * 1 * 2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH1)) = N3.frac (2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748) (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748 : Int) * 2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 = (2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748 : Int) * 2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P05LogY ^ 2) * q11EdgeS003G004082P05LogH1)) = q11EdgeS003G004082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 0 5 q11EdgeS003G004082P05LogH1 q11EdgeS003G004082P05LogH0 q11EdgeS003G004082P05LogH1_exact hBridge32
theorem q11EdgeS003G004082P05LogP0_exact : (q11EdgeS003G004082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P05LogP0 := by
  have hBridge1 : q11EdgeS003G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P05LogP1_exact : (q11EdgeS003G004082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P05LogP1 := by
  have hBridge1 : q11EdgeS003G004082P05LogP1 = N3.frac (7823529339760004774121) (1411254532631827066075369) := rfl
  have hBridge2 : q11EdgeS003G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt4 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge8 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge10 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7823529339760004774121 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1 * 1411254532631827066075369 := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogP0 * (q11EdgeS003G004082P05LogY ^ 2)) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7823529339760004774121 : Int) * 1411254532631827066075369 = (7823529339760004774121 : Int) * 1411254532631827066075369 := rfl
  have hBridge19 : (q11EdgeS003G004082P05LogP0 * (q11EdgeS003G004082P05LogY ^ 2)) = q11EdgeS003G004082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 0 q11EdgeS003G004082P05LogP0 q11EdgeS003G004082P05LogP1 q11EdgeS003G004082P05LogP0_exact hBridge19
theorem q11EdgeS003G004082P05LogP2_exact : (q11EdgeS003G004082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P05LogP2 := by
  have hBridge1 : q11EdgeS003G004082P05LogP2 = N3.frac (61207611330085616217809030128724712231322641) (1991639355873876645277461351070024704280388486161) := rfl
  have hBridge2 : q11EdgeS003G004082P05LogP1 = N3.frac (7823529339760004774121) (1411254532631827066075369) := rfl
  have hBridge3 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt4 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge8 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge10 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge9.trans hBridge8
  have hInt11 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1991639355873876645277461351070024704280388486161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7823529339760004774121 : Int) * (7823529339760004774121 : Int) * (1991639355873876645277461351070024704280388486161 : Int) = (61207611330085616217809030128724712231322641 : Int) * 1411254532631827066075369 * 1411254532631827066075369 := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogP1 * (q11EdgeS003G004082P05LogY ^ 2)) = N3.frac (61207611330085616217809030128724712231322641) (1991639355873876645277461351070024704280388486161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1991639355873876645277461351070024704280388486161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991639355873876645277461351070024704280388486161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61207611330085616217809030128724712231322641 : Int) * 1991639355873876645277461351070024704280388486161 = (61207611330085616217809030128724712231322641 : Int) * 1991639355873876645277461351070024704280388486161 := rfl
  have hBridge19 : (q11EdgeS003G004082P05LogP1 * (q11EdgeS003G004082P05LogY ^ 2)) = q11EdgeS003G004082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 1 q11EdgeS003G004082P05LogP1 q11EdgeS003G004082P05LogP2 q11EdgeS003G004082P05LogP1_exact hBridge19
theorem q11EdgeS003G004082P05LogP3_exact : (q11EdgeS003G004082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P05LogP3 := by
  have hBridge1 : q11EdgeS003G004082P05LogP3 = N3.frac (478859543057551708685330840636419779076580345111621388674278173561) (2810710068344940886958802942596854783520544703837122722140194833439468409) := rfl
  have hBridge2 : q11EdgeS003G004082P05LogP2 = N3.frac (61207611330085616217809030128724712231322641) (1991639355873876645277461351070024704280388486161) := rfl
  have hBridge3 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt4 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge8 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge10 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge9.trans hBridge8
  have hInt11 : (1991639355873876645277461351070024704280388486161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2810710068344940886958802942596854783520544703837122722140194833439468409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61207611330085616217809030128724712231322641 : Int) * (7823529339760004774121 : Int) * (2810710068344940886958802942596854783520544703837122722140194833439468409 : Int) = (478859543057551708685330840636419779076580345111621388674278173561 : Int) * 1991639355873876645277461351070024704280388486161 * 1411254532631827066075369 := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogP2 * (q11EdgeS003G004082P05LogY ^ 2)) = N3.frac (478859543057551708685330840636419779076580345111621388674278173561) (2810710068344940886958802942596854783520544703837122722140194833439468409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2810710068344940886958802942596854783520544703837122722140194833439468409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2810710068344940886958802942596854783520544703837122722140194833439468409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478859543057551708685330840636419779076580345111621388674278173561 : Int) * 2810710068344940886958802942596854783520544703837122722140194833439468409 = (478859543057551708685330840636419779076580345111621388674278173561 : Int) * 2810710068344940886958802942596854783520544703837122722140194833439468409 := rfl
  have hBridge19 : (q11EdgeS003G004082P05LogP2 * (q11EdgeS003G004082P05LogY ^ 2)) = q11EdgeS003G004082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 2 q11EdgeS003G004082P05LogP2 q11EdgeS003G004082P05LogP3 q11EdgeS003G004082P05LogP2_exact hBridge19
theorem q11EdgeS003G004082P05LogP4_exact : (q11EdgeS003G004082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P05LogP4 := by
  have hBridge1 : q11EdgeS003G004082P05LogP4 = N3.frac (3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881) (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921) := rfl
  have hBridge2 : q11EdgeS003G004082P05LogP3 = N3.frac (478859543057551708685330840636419779076580345111621388674278173561) (2810710068344940886958802942596854783520544703837122722140194833439468409) := rfl
  have hBridge3 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt4 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge8 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge10 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge9.trans hBridge8
  have hInt11 : (2810710068344940886958802942596854783520544703837122722140194833439468409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478859543057551708685330840636419779076580345111621388674278173561 : Int) * (7823529339760004774121 : Int) * (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 : Int) = (3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881 : Int) * 2810710068344940886958802942596854783520544703837122722140194833439468409 * 1411254532631827066075369 := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogP3 * (q11EdgeS003G004082P05LogY ^ 2)) = N3.frac (3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881) (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881 : Int) * 3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 = (3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881 : Int) * 3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 := rfl
  have hBridge19 : (q11EdgeS003G004082P05LogP3 * (q11EdgeS003G004082P05LogY ^ 2)) = q11EdgeS003G004082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 3 q11EdgeS003G004082P05LogP3 q11EdgeS003G004082P05LogP4 q11EdgeS003G004082P05LogP3_exact hBridge19
theorem q11EdgeS003G004082P05LogP5_exact : (q11EdgeS003G004082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P05LogP5 := by
  have hBridge1 : q11EdgeS003G004082P05LogP5 = N3.frac (29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601) (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849) := rfl
  have hBridge2 : q11EdgeS003G004082P05LogP4 = N3.frac (3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881) (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921) := rfl
  have hBridge3 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt4 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge8 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge10 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge9.trans hBridge8
  have hInt11 : (3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3746371684734825097266406810703236032929561919854748331300803645533284737118948239214881 : Int) * (7823529339760004774121 : Int) * (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 : Int) = (29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601 : Int) * 3966627323865710262063594233726455137991582826079170490586934823249707584597481945859657288517921 * 1411254532631827066075369 := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogP4 * (q11EdgeS003G004082P05LogY ^ 2)) = N3.frac (29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601) (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601 : Int) * 5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 = (29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601 : Int) * 5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 := rfl
  have hBridge19 : (q11EdgeS003G004082P05LogP4 * (q11EdgeS003G004082P05LogY ^ 2)) = q11EdgeS003G004082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 4 q11EdgeS003G004082P05LogP4 q11EdgeS003G004082P05LogP5 q11EdgeS003G004082P05LogP4_exact hBridge19
theorem q11EdgeS003G004082P05LogP6_exact : (q11EdgeS003G004082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P05LogP6 := by
  have hBridge1 : q11EdgeS003G004082P05LogP6 = N3.frac (229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721) (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281) := rfl
  have hBridge2 : q11EdgeS003G004082P05LogP5 = N3.frac (29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601) (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849) := rfl
  have hBridge3 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hInt4 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge8 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge10 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge9.trans hBridge8
  have hInt11 : (5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29309848793169022949527463354476583688596206706771170013195820465767378390620291299541274949747255308786894601 : Int) * (7823529339760004774121 : Int) * (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 : Int) = (229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721 : Int) * 5597920790066737870988619262213693628636682071377173252634353290099853444450107811110301004171753303615262024028093187849 * 1411254532631827066075369 := rfl
  have hBridge15 : (q11EdgeS003G004082P05LogP5 * (q11EdgeS003G004082P05LogY ^ 2)) = N3.frac (229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721) (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721 : Int) * 7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 = (229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721 : Int) * 7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 := rfl
  have hBridge19 : (q11EdgeS003G004082P05LogP5 * (q11EdgeS003G004082P05LogY ^ 2)) = q11EdgeS003G004082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05LogY ^ 2) 5 q11EdgeS003G004082P05LogP5 q11EdgeS003G004082P05LogP6 q11EdgeS003G004082P05LogP5_exact hBridge19
def q11EdgeS003G004082P05LogPositive : QI := ⟨((231539260517 : Rat) / 274877906944), ((463078521035 : Rat) / 549755813888)⟩
theorem q11EdgeS003G004082P05LogPositive_exact : logPos q11EdgeS003G004082P05LogArgument q11EdgeS003G004082P05LogK = q11EdgeS003G004082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P05LogArgument q11EdgeS003G004082P05LogK q11EdgeS003G004082P05LogDown q11EdgeS003G004082P05LogUp q11EdgeS003G004082P05LogY q11EdgeS003G004082P05LogH0 q11EdgeS003G004082P05LogP6 q11EdgeS003G004082P05LogPositive
    q11EdgeS003G004082P05LogDown_exact q11EdgeS003G004082P05LogUp_exact q11EdgeS003G004082P05LogY_exact q11EdgeS003G004082P05LogH0_exact q11EdgeS003G004082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P05LogDown = N3.frac (638206530899) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G004082P05LogUp = N3.frac (1276413061799) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082P05LogY = N3.frac (88450717011) (1187962344787) := rfl
  have hBridge7 : q11EdgeS003G004082P05LogH0 = N3.frac (2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748) (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865) := rfl
  have hBridge8 : q11EdgeS003G004082P05LogP6 = N3.frac (229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721) (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638206530899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638206530898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1187962344787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187962344786 rfl
  have hInt15 : (0 : Int) * 1187962344787 ≤ (88450717011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88450717011 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G004082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88450717011 : Int) * (2159195375268161988919652132678000191233347401587647837588983863525767103588794269362469398748112659727434252682471977872748 : Int) * (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 : Int) = (190982379109304144320039068404064420500184694084081210995709300243763070786225564430078288172816630535897823477125596554759887116916228 : Int) * 1187962344787 * 2155199504175694080330618415952272047025122597480211702264226016688443576113291507277465886606125021891875879250815877321865 := rfl
  have hBridge21 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0) = N3.frac (190982379109304144320039068404064420500184694084081210995709300243763070786225564430078288172816630535897823477125596554759887116916228) (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (190982379109304144320039068404064420500184694084081210995709300243763070786225564430078288172816630535897823477125596554759887116916228 : Int) * (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 : Int) = (381964758218608288640078136808128841000369388168162421991418600487526141572451128860156576345633261071795646954251193109519774233832456 : Int) * 1 * 2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) = N3.frac (381964758218608288640078136808128841000369388168162421991418600487526141572451128860156576345633261071795646954251193109519774233832456) (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9385010733282550085433479737375061737810355447872556360678645993718309677823406314723262362688159923184605834247350569562062626035360010807290400064898802147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88450717011 : Int) * (229306461977287218843165513474524794446626343834968131639351566913221508110559256817381312805000490762116792806618500676758039420721 : Int) * (9385010733282550085433479737375061737810355447872556360678645993718309677823406314723262362688159923184605834247350569562062626035360010807290400064898802147 : Int) = (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931 : Int) * 1187962344787 * 7900091088295622271798898879465937280307146510252375522359172066165795286985060718276453699953801617571275442059598478873298885610193876508991281 := rfl
  have hBridge31 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) = N3.frac (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931) (9385010733282550085433479737375061737810355447872556360678645993718309677823406314723262362688159923184605834247350569562062626035360010807290400064898802147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1187962344787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88450717011 : Int) * (88450717011 : Int) * (1411254532631827066075369 : Int) = (7823529339760004774121 : Int) * 1187962344787 * 1187962344787 := rfl
  have hBridge36 : (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) = N3.frac (7823529339760004774121) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G004082P05LogY ^ 2) = (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogY) := pow_two q11EdgeS003G004082P05LogY
  have hBridge38 : (q11EdgeS003G004082P05LogY ^ 2) = N3.frac (7823529339760004774121) (1411254532631827066075369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411254532631827066075369 - (7823529339760004774121 : Int) * 1) * (1411254532631827066075369 : Int) = (1403431003292067061301248 : Int) * 1 * 1411254532631827066075369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2)) = N3.frac (1403431003292067061301248) (1411254532631827066075369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9385010733282550085433479737375061737810355447872556360678645993718309677823406314723262362688159923184605834247350569562062626035360010807290400064898802147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411254532631827066075369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9332983331330563817798415065212227806280711311939966248916904474015324021056726222359681161677784773688153788123072740934879512282850105579808511813614567424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1403431003292067061301248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931 : Int) * 1411254532631827066075369 * (9332983331330563817798415065212227806280711311939966248916904474015324021056726222359681161677784773688153788123072740934879512282850105579808511813614567424 : Int) = (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931 : Int) * 9385010733282550085433479737375061737810355447872556360678645993718309677823406314723262362688159923184605834247350569562062626035360010807290400064898802147 * (1403431003292067061301248 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))) = N3.frac (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931) (9332983331330563817798415065212227806280711311939966248916904474015324021056726222359681161677784773688153788123072740934879512282850105579808511813614567424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9332983331330563817798415065212227806280711311939966248916904474015324021056726222359681161677784773688153788123072740934879512282850105579808511813614567424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931 : Int) * (4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 : Int) = (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931 : Int) * 1 * 9332983331330563817798415065212227806280711311939966248916904474015324021056726222359681161677784773688153788123072740934879512282850105579808511813614567424 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2)))) = N3.frac (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931) (4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G004082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G004082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G004082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276413061799 : Int) * 549755813888 - (638206530899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G004082P05LogUp - q11EdgeS003G004082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276413061798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638206530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276413061798 : Int) = (1 : Int) * 1099511627776 * (638206530899 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G004082P05LogUp - q11EdgeS003G004082P05LogDown) / q11EdgeS003G004082P05LogDown) = N3.frac (1) (1276413061798) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((381964758218608288640078136808128841000369388168162421991418600487526141572451128860156576345633261071795646954251193109519774233832456 : Int) * 4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 - (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931 : Int) * 2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755) * (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) = (38290084560638402204046900033246178965472714371133385901751086880970411396186022544897102595969810118750917778566912205939640632105626681643219119968508950587 : Int) * 2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 * 4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) = N3.frac (38290084560638402204046900033246178965472714371133385901751086880970411396186022544897102595969810118750917778566912205939640632105626681643219119968508950587) (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G004082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38290084560638402204046900033246178965472714371133385901751086880970411396186022544897102595969810118750917778566912205939640632105626681643219119968508950587 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160) * (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 : Int) = (20617598469216243994857638643589435371324483603174377915741326697677078958831121475386023396786582901160844388734396553890028573942801001080818088110382648016512847948911947 : Int) * 256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) + ((q11EdgeS003G004082P05LogK : Rat) * L2.lo)) = N3.frac (20617598469216243994857638643589435371324483603174377915741326697677078958831121475386023396786582901160844388734396553890028573942801001080818088110382648016512847948911947) (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((381964758218608288640078136808128841000369388168162421991418600487526141572451128860156576345633261071795646954251193109519774233832456 : Int) * 4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 + (20282320977146663303364059623769699951301491082204350697835680956580786408245718125700667004994769034116112159869133451197037329721375540584931 : Int) * 2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755) * (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) = (38290084560640633259354386166209549012031329038128029065770129359547173321091246431402009624963637192121467203160664978277226236785258355749488471277973292997 : Int) * 2560295856464337337282756989604424786464080968798732271654966655812932423525093282941791849260016138522744576300766510506091283303867755 * 4666491665665281908899207532606113903140355655969983124458452237007662010528363111179840580838892386844076894061536370467439756141425052789904255906807283712 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) = N3.frac (38290084560640633259354386166209549012031329038128029065770129359547173321091246431402009624963637192121467203160664978277226236785258355749488471277973292997) (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276413061798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38290084560640633259354386166209549012031329038128029065770129359547173321091246431402009624963637192121467203160664978277226236785258355749488471277973292997 : Int) * 1276413061798 + (1 : Int) * 256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160) * (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) = (38290084560841710049692189851767330274203972081506406414152969158642357222031809321512149907214320998552756457842034463212049895251191200925822786030593918917 : Int) * 256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 * 1276413061798 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) + ((q11EdgeS003G004082P05LogUp - q11EdgeS003G004082P05LogDown) / q11EdgeS003G004082P05LogDown)) = N3.frac (38290084560841710049692189851767330274203972081506406414152969158642357222031809321512149907214320998552756457842034463212049895251191200925822786030593918917) (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G004082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38290084560841710049692189851767330274203972081506406414152969158642357222031809321512149907214320998552756457842034463212049895251191200925822786030593918917 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160) * (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 : Int) = (20617598469235632941953695282319745984357846385144054579814755980699987636665727803363248578540082013377481991656956419703172637159863857722426598380488329076678704698911413 : Int) * 256657041611590504989456414293336264672719561078349071845214873035421410579059971114891231946139081276424229173384500375709186587778377903444734074874400604160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) + ((q11EdgeS003G004082P05LogUp - q11EdgeS003G004082P05LogDown) / q11EdgeS003G004082P05LogDown)) + ((q11EdgeS003G004082P05LogK : Rat) * L2.hi)) = N3.frac (20617598469235632941953695282319745984357846385144054579814755980699987636665727803363248578540082013377481991656956419703172637159863857722426598380488329076678704698911413) (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (926157042068 : Int) * 24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 ≤ (20617598469216243994857638643589435371324483603174377915741326697677078958831121475386023396786582901160844388734396553890028573942801001080818088110382648016512847948911947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16395212762268972683508120465299101133479378256882033399020636632821706117371826696944041863841451642524986565456692881567158633648851681367624975450611175525757734063439872 rfl
  have hInt114 : (20617598469216243994857638643589435371324483603174377915741326697677078958831121475386023396786582901160844388734396553890028573942801001080818088110382648016512847948911947 : Int) * 1099511627776 < ((926157042068 : Int)+1) * 24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8081510108709430883754187111198574254162486622568676119909309602398383850266186295427634766764158373003141979673512308682206847515925874426588708142604824474242265936560127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) + ((q11EdgeS003G004082P05LogK : Rat) * L2.lo))) = N3.frac (926157042068) 1099511627776 := root129_rdn_cert (926157042068 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((926157042070 : Int)-1) * 24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 < (20617598469235632941953695282319745984357846385144054579814755980699987636665727803363248578540082013377481991656956419703172637159863857722426598380488329076678704698911413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13236862673738552197300800895202579144452485765209093647033612661725590728122802750059628090321939965871390953344650495501221876207579903591722105865449723255307682854207487 rfl
  have hInt118 : (20617598469235632941953695282319745984357846385144054579814755980699987636665727803363248578540082013377481991656956419703172637159863857722426598380488329076678704698911413 : Int) * 1099511627776 ≤ (926157042070 : Int) * 24476722870978403567262307576497675387641864879450709518929946235220089967638012992371676630605610015528128545130205190249365481164777555794213683593216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11239860197239851369961506681295096243189379114241615871896333573494499239515210242312048540283670049656737591785554694748143604957197652202491577727766276744692317145792512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) + ((q11EdgeS003G004082P05LogUp - q11EdgeS003G004082P05LogDown) / q11EdgeS003G004082P05LogDown)) + ((q11EdgeS003G004082P05LogK : Rat) * L2.hi))) = N3.frac (926157042070) 1099511627776 := root129_rup_cert (926157042070 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G004082P05LogPositive.lo = N3.frac (231539260517) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G004082P05LogPositive.hi = N3.frac (463078521035) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (926157042068 : Int) * 274877906944 = (231539260517 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) + ((q11EdgeS003G004082P05LogK : Rat) * L2.lo))) = q11EdgeS003G004082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (926157042070 : Int) * 549755813888 = (463078521035 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P05LogY * q11EdgeS003G004082P05LogP6) / ((1 : Rat) - (q11EdgeS003G004082P05LogY ^ 2))))) + ((q11EdgeS003G004082P05LogUp - q11EdgeS003G004082P05LogDown) / q11EdgeS003G004082P05LogDown)) + ((q11EdgeS003G004082P05LogK : Rat) * L2.hi))) = q11EdgeS003G004082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G004082P05LogValue : QI := ⟨((231539260517 : Rat) / 274877906944), ((463078521035 : Rat) / 549755813888)⟩
theorem q11EdgeS003G004082P05LogValue_exact : logI q11EdgeS003G004082P05LogArgument = q11EdgeS003G004082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P05LogArgument q11EdgeS003G004082P05LogK q11EdgeS003G004082P05LogPositive q11EdgeS003G004082P05LogValue q11EdgeS003G004082P05LogK_exact q11EdgeS003G004082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P05LogArgument = N3.frac (923663217700040216003577229669321963928089) (397825154883257628213409735292290506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397825154883257628213409735292290506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397825154883257628213409735292290506249999 rfl
  have hInt7 : (0 : Int) * 397825154883257628213409735292290506250000 < (923663217700040216003577229669321963928089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923663217700040216003577229669321963928088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P05LogPositive.lo = N3.frac (231539260517) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G004082P05LogPositive.hi = N3.frac (463078521035) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G004082P05LogValue.lo = N3.frac (231539260517) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G004082P05LogValue.hi = N3.frac (463078521035) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (231539260517 : Int) * 274877906944 = (231539260517 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G004082P05LogPositive.lo = q11EdgeS003G004082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (463078521035 : Int) * 549755813888 = (463078521035 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G004082P05LogPositive.hi = q11EdgeS003G004082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P05AtanMagnitude : Rat := ((951246685142282934533 : Rat) / 137087423587500000000)
def q11EdgeS003G004082P05AtanReduced : Rat := ((137087423587500000000 : Rat) / 951246685142282934533)
def q11EdgeS003G004082P05AtanRatio : Rat := ((-402896990792282934533 : Rat) / 3942074164156631738132)
def q11EdgeS003G004082P05AtanDown : Rat := ((-112374833077 : Rat) / 1099511627776)
def q11EdgeS003G004082P05AtanUp : Rat := ((-28093708269 : Rat) / 274877906944)
def q11EdgeS003G004082P05AtanIndex : Nat := 1
theorem q11EdgeS003G004082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P05AtanArgument = q11EdgeS003G004082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P05AtanArgument = N3.frac (951246685142282934533) (137087423587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt5 : (0 : Int) * 137087423587500000000 ≤ (951246685142282934533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951246685142282934533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P05AtanMagnitude = N3.frac (951246685142282934533) (137087423587500000000) := rfl
  have hInt8 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (951246685142282934533 : Int) * 137087423587500000000 = (951246685142282934533 : Int) * 137087423587500000000 := rfl
  have hBridge11 : q11EdgeS003G004082P05AtanArgument = q11EdgeS003G004082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P05AtanMagnitude = q11EdgeS003G004082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P05AtanMagnitude = N3.frac (951246685142282934533) (137087423587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt5 : (1 : Int) * 137087423587500000000 < (951246685142282934533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814159261554782934532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137087423587500000000 * (951246685142282934533 : Int) = (137087423587500000000 : Int) * 1 * (951246685142282934533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P05AtanMagnitude) = N3.frac (137087423587500000000) (951246685142282934533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P05AtanReduced = N3.frac (137087423587500000000) (951246685142282934533) := rfl
  have hInt14 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137087423587500000000 : Int) * 951246685142282934533 = (137087423587500000000 : Int) * 951246685142282934533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P05AtanMagnitude) = q11EdgeS003G004082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P05AtanIndex_exact : atIdx q11EdgeS003G004082P05AtanReduced = q11EdgeS003G004082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P05AtanReduced = N3.frac (137087423587500000000) (951246685142282934533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (951246685142282934533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951246685142282934532 rfl
  have hInt12 : (1 : Int) * 951246685142282934533 ≤ (137087423587500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145452703557717065467 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G004082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (951246685142282934533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951246685142282934532 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (137087423587500000000 : Int) * 8 < (3 : Int) * 951246685142282934533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757040666726848803598 rfl
  have hBridge25 : q11EdgeS003G004082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G004082P05AtanIndex]
theorem q11EdgeS003G004082P05AtanRatio_exact : (q11EdgeS003G004082P05AtanReduced - (q11EdgeS003G004082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P05AtanReduced * ((q11EdgeS003G004082P05AtanIndex : Rat) / 4)) = q11EdgeS003G004082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P05AtanReduced = N3.frac (137087423587500000000) (951246685142282934533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G004082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G004082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3804986740569131738132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137087423587500000000 : Int) * 4 - (1 : Int) * 951246685142282934533) * (3804986740569131738132 : Int) = (-402896990792282934533 : Int) * 951246685142282934533 * 4 := rfl
  have hBridge16 : (q11EdgeS003G004082P05AtanReduced - ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-402896990792282934533) (3804986740569131738132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137087423587500000000 : Int) * (1 : Int) * (951246685142282934533 : Int) = (34271855896875000000 : Int) * 951246685142282934533 * 4 := rfl
  have hBridge22 : (q11EdgeS003G004082P05AtanReduced * ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (34271855896875000000) (951246685142282934533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 951246685142282934533 + (34271855896875000000 : Int) * 1) * (951246685142282934533 : Int) = (985518541039157934533 : Int) * 1 * 951246685142282934533 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P05AtanReduced * ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (985518541039157934533) (951246685142282934533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3804986740569131738132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (951246685142282934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3942074164156631738132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (985518541039157934533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-402896990792282934533 : Int) * 951246685142282934533 * (3942074164156631738132 : Int) = (-402896990792282934533 : Int) * 3804986740569131738132 * (985518541039157934533 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P05AtanReduced - ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P05AtanReduced * ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-402896990792282934533) (3942074164156631738132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P05AtanRatio = N3.frac (-402896990792282934533) (3942074164156631738132) := rfl
  have hInt35 : (3942074164156631738132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3942074164156631738132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-402896990792282934533 : Int) * 3942074164156631738132 = (-402896990792282934533 : Int) * 3942074164156631738132 := rfl
  have hBridge38 : ((q11EdgeS003G004082P05AtanReduced - ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P05AtanReduced * ((q11EdgeS003G004082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P05AtanDown_exact : rdn q11EdgeS003G004082P05AtanRatio = q11EdgeS003G004082P05AtanDown := by
  have hBridge1 : q11EdgeS003G004082P05AtanRatio = N3.frac (-402896990792282934533) (3942074164156631738132) := rfl
  have hInt2 : 0 < (3942074164156631738132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-112374833077 : Int) * 3942074164156631738132 ≤ (-402896990792282934533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2180694807619003403556 rfl
  have hInt4 : (-402896990792282934533 : Int) * 1099511627776 < ((-112374833077 : Int)+1) * 3942074164156631738132 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1761379356537628334575 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P05AtanRatio) = N3.frac (-112374833077) 1099511627776 := root129_rdn_cert (-112374833077 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112374833077 : Int) * 1099511627776 = (-112374833077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P05AtanRatio) = q11EdgeS003G004082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P05AtanUp_exact : rup q11EdgeS003G004082P05AtanRatio = q11EdgeS003G004082P05AtanUp := by
  have hBridge1 : q11EdgeS003G004082P05AtanRatio = N3.frac (-402896990792282934533) (3942074164156631738132) := rfl
  have hInt2 : 0 < (3942074164156631738132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-112374833076 : Int)-1) * 3942074164156631738132 < (-402896990792282934533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180694807619003403555 rfl
  have hInt4 : (-402896990792282934533 : Int) * 1099511627776 ≤ (-112374833076 : Int) * 3942074164156631738132 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1761379356537628334576 rfl
  have hBridge5 : (rup q11EdgeS003G004082P05AtanRatio) = N3.frac (-112374833076) 1099511627776 := root129_rup_cert (-112374833076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P05AtanUp = N3.frac (-28093708269) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112374833076 : Int) * 274877906944 = (-28093708269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P05AtanRatio) = q11EdgeS003G004082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P05AtanH0 : Rat := ((8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082P05AtanH1 : Rat := ((2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082P05AtanH2 : Rat := ((1215362887507222769521779411289453324871957532948761530518894079488671846413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082P05AtanH3 : Rat := ((143523192769609633209371715136775261639086903312399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082P05AtanH4 : Rat := ((13184531087779168402176575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P05AtanP1 : Rat := ((12628103109083613287929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082P05AtanP2 : Rat := ((159468988133647220323506825324440297857109041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082P05AtanP3 : Rat := ((2013790824852928296897049456028104335767093853869605448944682066089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082P05AtanP4 : Rat := ((25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082P05AtanP5 : Rat := ((321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082P05AtanP6 : Rat := ((4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082P05AtanH6_exact : hsum (-q11EdgeS003G004082P05AtanDown ^ 2) 6 0 = q11EdgeS003G004082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge8 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (-12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P05AtanH5_exact : hsum (-q11EdgeS003G004082P05AtanDown ^ 2) 5 1 = q11EdgeS003G004082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge8 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (-12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12628103109083613287929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH6)) = q11EdgeS003G004082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P05AtanDown ^ 2) 5 0 q11EdgeS003G004082P05AtanH6 q11EdgeS003G004082P05AtanH5 q11EdgeS003G004082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f55025f80c0d620a : q11EdgeS003G004082P05AtanH4 = N3.frac (13184531087779168402176575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanH4_exact : hsum (-q11EdgeS003G004082P05AtanDown ^ 2) 4 2 = q11EdgeS003G004082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge8 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (-12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P05AtanH4 = N3.frac (13184531087779168402176575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f55025f80c0d620a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12628103109083613287929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12628103109083613287929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH5) = N3.frac (-12628103109083613287929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12628103109083613287929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13184531087779168402176575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH5)) = N3.frac (13184531087779168402176575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13184531087779168402176575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13184531087779168402176575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH5)) = q11EdgeS003G004082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P05AtanDown ^ 2) 4 1 q11EdgeS003G004082P05AtanH5 q11EdgeS003G004082P05AtanH4 q11EdgeS003G004082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07b0790c2016ee2f : q11EdgeS003G004082P05AtanH3 = N3.frac (143523192769609633209371715136775261639086903312399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanH3_exact : hsum (-q11EdgeS003G004082P05AtanDown ^ 2) 3 3 = q11EdgeS003G004082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge8 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (-12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P05AtanH3 = N3.frac (143523192769609633209371715136775261639086903312399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07b0790c2016ee2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P05AtanH4 = N3.frac (13184531087779168402176575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f55025f80c0d620a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12628103109083613287929 : Int) * (13184531087779168402176575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-166495618021393670399011900305251043835774063175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH4) = N3.frac (-166495618021393670399011900305251043835774063175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-166495618021393670399011900305251043835774063175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143523192769609633209371715136775261639086903312399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH4)) = N3.frac (143523192769609633209371715136775261639086903312399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143523192769609633209371715136775261639086903312399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143523192769609633209371715136775261639086903312399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH4)) = q11EdgeS003G004082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P05AtanDown ^ 2) 3 2 q11EdgeS003G004082P05AtanH4 q11EdgeS003G004082P05AtanH3 q11EdgeS003G004082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6584e336371045d0 : q11EdgeS003G004082P05AtanH2 = N3.frac (1215362887507222769521779411289453324871957532948761530518894079488671846413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanH2_exact : hsum (-q11EdgeS003G004082P05AtanDown ^ 2) 2 4 = q11EdgeS003G004082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge8 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (-12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P05AtanH2 = N3.frac (1215362887507222769521779411289453324871957532948761530518894079488671846413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6584e336371045d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P05AtanH3 = N3.frac (143523192769609633209371715136775261639086903312399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07b0790c2016ee2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12628103109083613287929 : Int) * (143523192769609633209371715136775261639086903312399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1812425676839514175889151345077841319297761517208481491875803601422731671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH3) = N3.frac (-1812425676839514175889151345077841319297761517208481491875803601422731671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1812425676839514175889151345077841319297761517208481491875803601422731671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215362887507222769521779411289453324871957532948761530518894079488671846413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH3)) = N3.frac (1215362887507222769521779411289453324871957532948761530518894079488671846413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215362887507222769521779411289453324871957532948761530518894079488671846413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215362887507222769521779411289453324871957532948761530518894079488671846413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH3)) = q11EdgeS003G004082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P05AtanDown ^ 2) 2 3 q11EdgeS003G004082P05AtanH3 q11EdgeS003G004082P05AtanH2 q11EdgeS003G004082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51fe5833224dbc27 : q11EdgeS003G004082P05AtanH1 = N3.frac (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanH1_exact : hsum (-q11EdgeS003G004082P05AtanDown ^ 2) 1 5 = q11EdgeS003G004082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge8 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (-12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P05AtanH1 = N3.frac (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51fe5833224dbc27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P05AtanH2 = N3.frac (1215362887507222769521779411289453324871957532948761530518894079488671846413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6584e336371045d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12628103109083613287929 : Int) * (1215362887507222769521779411289453324871957532948761530518894079488671846413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15347727858394797602804935281411704578278523122759750783505550010687825085411715530204926234848677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH2) = N3.frac (-15347727858394797602804935281411704578278523122759750783505550010687825085411715530204926234848677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15347727858394797602804935281411704578278523122759750783505550010687825085411715530204926234848677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH2)) = N3.frac (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH2)) = q11EdgeS003G004082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P05AtanDown ^ 2) 1 4 q11EdgeS003G004082P05AtanH2 q11EdgeS003G004082P05AtanH1 q11EdgeS003G004082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e432b7a6bd9768ae : q11EdgeS003G004082P05AtanH0 = N3.frac (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanH0_exact : hsum (-q11EdgeS003G004082P05AtanDown ^ 2) 0 6 = q11EdgeS003G004082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge8 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (-12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P05AtanH0 = N3.frac (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e432b7a6bd9768ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P05AtanH1 = N3.frac (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51fe5833224dbc27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12628103109083613287929 : Int) * (2451717298630256347563445135344420987787845200199174198505327507023975958191228119746316284176896603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30960538841426817768543807789693710697385286451681614808868443644920343885461141307195297782330065532221822969436301005187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH1) = N3.frac (-30960538841426817768543807789693710697385286451681614808868443644920343885461141307195297782330065532221822969436301005187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30960538841426817768543807789693710697385286451681614808868443644920343885461141307195297782330065532221822969436301005187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH1)) = N3.frac (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P05AtanDown ^ 2)) * q11EdgeS003G004082P05AtanH1)) = q11EdgeS003G004082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P05AtanDown ^ 2) 0 5 q11EdgeS003G004082P05AtanH1 q11EdgeS003G004082P05AtanH0 q11EdgeS003G004082P05AtanH1_exact hBridge33
theorem q11EdgeS003G004082P05AtanP0_exact : (q11EdgeS003G004082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0a00507fd55ade1 : q11EdgeS003G004082P05AtanP1 = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanP1_exact : (q11EdgeS003G004082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P05AtanP1 = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0a00507fd55ade1
  have hBridge2 : q11EdgeS003G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge10 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12628103109083613287929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05AtanP0 * (q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12628103109083613287929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12628103109083613287929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P05AtanP0 * (q11EdgeS003G004082P05AtanDown ^ 2)) = q11EdgeS003G004082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05AtanDown ^ 2) 0 q11EdgeS003G004082P05AtanP0 q11EdgeS003G004082P05AtanP1 q11EdgeS003G004082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32b25dc0b39ade7b : q11EdgeS003G004082P05AtanP2 = N3.frac (159468988133647220323506825324440297857109041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanP2_exact : (q11EdgeS003G004082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P05AtanP2 = N3.frac (159468988133647220323506825324440297857109041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32b25dc0b39ade7b
  have hBridge2 : q11EdgeS003G004082P05AtanP1 = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0a00507fd55ade1
  have hBridge3 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge10 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12628103109083613287929 : Int) * (12628103109083613287929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (159468988133647220323506825324440297857109041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05AtanP1 * (q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (159468988133647220323506825324440297857109041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159468988133647220323506825324440297857109041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (159468988133647220323506825324440297857109041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P05AtanP1 * (q11EdgeS003G004082P05AtanDown ^ 2)) = q11EdgeS003G004082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05AtanDown ^ 2) 1 q11EdgeS003G004082P05AtanP1 q11EdgeS003G004082P05AtanP2 q11EdgeS003G004082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa00e3b1ef1eab13 : q11EdgeS003G004082P05AtanP3 = N3.frac (2013790824852928296897049456028104335767093853869605448944682066089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanP3_exact : (q11EdgeS003G004082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P05AtanP3 = N3.frac (2013790824852928296897049456028104335767093853869605448944682066089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa00e3b1ef1eab13
  have hBridge2 : q11EdgeS003G004082P05AtanP2 = N3.frac (159468988133647220323506825324440297857109041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32b25dc0b39ade7b
  have hBridge3 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge10 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159468988133647220323506825324440297857109041 : Int) * (12628103109083613287929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2013790824852928296897049456028104335767093853869605448944682066089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05AtanP2 * (q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (2013790824852928296897049456028104335767093853869605448944682066089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2013790824852928296897049456028104335767093853869605448944682066089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2013790824852928296897049456028104335767093853869605448944682066089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P05AtanP2 * (q11EdgeS003G004082P05AtanDown ^ 2)) = q11EdgeS003G004082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05AtanDown ^ 2) 2 q11EdgeS003G004082P05AtanP2 q11EdgeS003G004082P05AtanP3 q11EdgeS003G004082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bbeaae25744bdd23 : q11EdgeS003G004082P05AtanP4 = N3.frac (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanP4_exact : (q11EdgeS003G004082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P05AtanP4 = N3.frac (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbeaae25744bdd23
  have hBridge2 : q11EdgeS003G004082P05AtanP3 = N3.frac (2013790824852928296897049456028104335767093853869605448944682066089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa00e3b1ef1eab13
  have hBridge3 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge10 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2013790824852928296897049456028104335767093853869605448944682066089 : Int) * (12628103109083613287929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05AtanP3 * (q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P05AtanP3 * (q11EdgeS003G004082P05AtanDown ^ 2)) = q11EdgeS003G004082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05AtanDown ^ 2) 3 q11EdgeS003G004082P05AtanP3 q11EdgeS003G004082P05AtanP4 q11EdgeS003G004082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c088eae5fd00fe88 : q11EdgeS003G004082P05AtanP5 = N3.frac (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanP5_exact : (q11EdgeS003G004082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P05AtanP5 = N3.frac (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c088eae5fd00fe88
  have hBridge2 : q11EdgeS003G004082P05AtanP4 = N3.frac (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbeaae25744bdd23
  have hBridge3 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge10 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25430358176369317965866911591362507747314248508488103561908845939019283381486262163939681 : Int) * (12628103109083613287929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05AtanP4 * (q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P05AtanP4 * (q11EdgeS003G004082P05AtanDown ^ 2)) = q11EdgeS003G004082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05AtanDown ^ 2) 4 q11EdgeS003G004082P05AtanP4 q11EdgeS003G004082P05AtanP5 q11EdgeS003G004082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9bafb113cdb16545 : q11EdgeS003G004082P05AtanP6 = N3.frac (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanP6_exact : (q11EdgeS003G004082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P05AtanP6 = N3.frac (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9bafb113cdb16545
  have hBridge2 : q11EdgeS003G004082P05AtanP5 = N3.frac (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c088eae5fd00fe88
  have hBridge3 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112374833077 : Int) * (-112374833077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12628103109083613287929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P05AtanDown ^ 2) = (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanDown) := pow_two q11EdgeS003G004082P05AtanDown
  have hBridge10 : (q11EdgeS003G004082P05AtanDown ^ 2) = N3.frac (12628103109083613287929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321137185152119270397311869294034404302878228939728912916639545980724491693050021990495208910839696148441410649 : Int) * (12628103109083613287929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P05AtanP5 * (q11EdgeS003G004082P05AtanDown ^ 2)) = N3.frac (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P05AtanP5 * (q11EdgeS003G004082P05AtanDown ^ 2)) = q11EdgeS003G004082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P05AtanDown ^ 2) 5 q11EdgeS003G004082P05AtanP5 q11EdgeS003G004082P05AtanP6 q11EdgeS003G004082P05AtanP5_exact hBridge19
def q11EdgeS003G004082P05AtanSeries : QI := ⟨((-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641 : Rat) / (3465 * 2 ^ 520)), ((-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G004082P05AtanShifted : QI := ⟨((162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223 : Rat) / (330448150634765625 * 2 ^ 520)), ((162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G004082P05AtanPositive : QI := ⟨((1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279 : Rat) / (330448150634765625 * 2 ^ 520)), ((1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G004082P05AtanValue : QI := ⟨((1569737925995 : Rat) / 1099511627776), ((1569737925997 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_32eb15eb947d1f26 : q11EdgeS003G004082P05AtanSeries.lo = N3.frac (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7510bf3f9958db46 : q11EdgeS003G004082P05AtanSeries.hi = N3.frac (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanSeries_exact : atser q11EdgeS003G004082P05AtanRatio = q11EdgeS003G004082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P05AtanRatio q11EdgeS003G004082P05AtanDown q11EdgeS003G004082P05AtanUp q11EdgeS003G004082P05AtanH0 q11EdgeS003G004082P05AtanP6 q11EdgeS003G004082P05AtanSeries
    q11EdgeS003G004082P05AtanDown_exact q11EdgeS003G004082P05AtanUp_exact q11EdgeS003G004082P05AtanH0_exact q11EdgeS003G004082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P05AtanDown = N3.frac (-112374833077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P05AtanUp = N3.frac (-28093708269) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082P05AtanH0 = N3.frac (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e432b7a6bd9768ae
  have hBridge7 : q11EdgeS003G004082P05AtanP6 = N3.frac (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9bafb113cdb16545
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-112374833077 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112374833076 rfl
  have hBridge11 : q11EdgeS003G004082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-112374833077 : Int) * (8916535288729711445389216123200742433855045285701577857149366226768423666402893598084525851333347520393182667916133763542653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1001994164696181323045989563140560497966931427594990586532679380789442938646441501114540519480276245487815755715845055113309419044733281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanH0) = N3.frac (-1001994164696181323045989563140560497966931427594990586532679380789442938646441501114540519480276245487815755715845055113309419044733281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G004082P05AtanDown) = N3.frac (112374833077) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-112374833077) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (112374833077 : Int) * (4055353486261837332369938414094877339685030853131213012699569242414440557154643807998644076273470328336705349324205111734181763755921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (455719671086903982940398798096681945087895169876214965080644374766126106064591975999239265513566084350349646682440524186838809697249070945398917 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G004082P05AtanDown) * q11EdgeS003G004082P05AtanP6) = N3.frac (455719671086903982940398798096681945087895169876214965080644374766126106064591975999239265513566084350349646682440524186838809697249070945398917) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (455719671086903982940398798096681945087895169876214965080644374766126106064591975999239265513566084350349646682440524186838809697249070945398917 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35055359314377229456953753699744765006761166913554997313895721135855854312660921230710712731812775719257665129418501860526062284403774688107609 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G004082P05AtanDown) * q11EdgeS003G004082P05AtanP6) / (13 : Rat)) = N3.frac (35055359314377229456953753699744765006761166913554997313895721135855854312660921230710712731812775719257665129418501860526062284403774688107609) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-1001994164696181323045989563140560497966931427594990586532679380789442938646441501114540519480276245487815755715845055113309419044733281 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (35055359314377229456953753699744765006761166913554997313895721135855854312660921230710712731812775719257665129418501860526062284403774688107609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanH0) - (((-q11EdgeS003G004082P05AtanDown) * q11EdgeS003G004082P05AtanP6) / (13 : Rat))) = N3.frac (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-1001994164696181323045989563140560497966931427594990586532679380789442938646441501114540519480276245487815755715845055113309419044733281 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (35055359314377229456953753699744765006761166913554997313895721135855854312660921230710712731812775719257665129418501860526062284403774688107609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1211336616804285271823470308971560238556179065914156960547599961171273846739928478344052614740253594171741849672515669653703696154792098837247357775379170578271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanH0) + (((-q11EdgeS003G004082P05AtanDown) * q11EdgeS003G004082P05AtanP6) / (13 : Rat))) = N3.frac (-1211336616804285271823470308971560238556179065914156960547599961171273846739928478344052614740253594171741849672515669653703696154792098837247357775379170578271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28093708269 : Int) * 1099511627776 - (-112374833077 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G004082P05AtanUp - q11EdgeS003G004082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1211336616804285271823470308971560238556179065914156960547599961171273846739928478344052614740253594171741849672515669653703696154792098837247357775379170578271 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanH0) + (((-q11EdgeS003G004082P05AtanDown) * q11EdgeS003G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P05AtanUp - q11EdgeS003G004082P05AtanDown)) = N3.frac (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G004082P05AtanSeries.lo = N3.frac (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32eb15eb947d1f26
  have hBridge53 : q11EdgeS003G004082P05AtanSeries.hi = N3.frac (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7510bf3f9958db46
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanH0) - (((-q11EdgeS003G004082P05AtanDown) * q11EdgeS003G004082P05AtanP6) / (13 : Rat))) = q11EdgeS003G004082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G004082P05AtanDown * q11EdgeS003G004082P05AtanH0) + (((-q11EdgeS003G004082P05AtanDown) * q11EdgeS003G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P05AtanUp - q11EdgeS003G004082P05AtanDown)) = q11EdgeS003G004082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_23722086fdad98ad : q11EdgeS003G004082P05AtanShifted.lo = N3.frac (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbec741050779e5c : q11EdgeS003G004082P05AtanShifted.hi = N3.frac (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanShifted_exact : atanS q11EdgeS003G004082P05AtanReduced = q11EdgeS003G004082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P05AtanReduced q11EdgeS003G004082P05AtanRatio q11EdgeS003G004082P05AtanIndex q11EdgeS003G004082P05AtanSeries q11EdgeS003G004082P05AtanShifted
    q11EdgeS003G004082P05AtanIndex_exact q11EdgeS003G004082P05AtanRatio_exact q11EdgeS003G004082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G004082P05AtanSeries.lo = N3.frac (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32eb15eb947d1f26
  have hBridge9 : q11EdgeS003G004082P05AtanSeries.hi = N3.frac (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7510bf3f9958db46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1211336616804528205463518943171696928069318297135653815434310897302659144087399959414439354924382419410973312208250125273050566372685544448878275933967756308641 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G004082P05AtanSeries.lo) = N3.frac (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1211336616793468413096625395889823004154945744664738067983265836133546867874826565269042126866536733524626849992446869337368022206459371601518623866792875118431 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G004082P05AtanSeries.hi) = N3.frac (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G004082P05AtanShifted.lo = N3.frac (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23722086fdad98ad
  have hBridge21 : q11EdgeS003G004082P05AtanShifted.hi = N3.frac (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbec741050779e5c
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G004082P05AtanSeries.lo) = q11EdgeS003G004082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G004082P05AtanSeries.hi) = q11EdgeS003G004082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G004082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_152d411b95353bce : q11EdgeS003G004082P05AtanPositive.lo = N3.frac (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e4aa1dab01a81c2 : q11EdgeS003G004082P05AtanPositive.hi = N3.frac (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P05AtanPositive_exact : atanP q11EdgeS003G004082P05AtanMagnitude = q11EdgeS003G004082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P05AtanMagnitude q11EdgeS003G004082P05AtanReduced q11EdgeS003G004082P05AtanShifted q11EdgeS003G004082P05AtanPositive
    q11EdgeS003G004082P05AtanReduced_exact q11EdgeS003G004082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P05AtanMagnitude = N3.frac (951246685142282934533) (137087423587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt7 : (1 : Int) * 137087423587500000000 < (951246685142282934533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814159261554782934532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P05AtanShifted.lo = N3.frac (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23722086fdad98ad
  have hBridge24 : q11EdgeS003G004082P05AtanShifted.hi = N3.frac (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbec741050779e5c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (162340049266662937822875096430620011315530256074014190737157537064313393060722788051749792265606472152749867205106769972452247718995837994873863680741514405034975923453945041 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P05AtanShifted.hi) = N3.frac (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (162340049265608193828097410199557457282557458800403811046140037666643712517192780686382366805905071004244548432724491914526176944421781939761188990915130875274560940846226223 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P05AtanShifted.lo) = N3.frac (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P05AtanPositive.lo = N3.frac (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_152d411b95353bce
  have hBridge46 : q11EdgeS003G004082P05AtanPositive.hi = N3.frac (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e4aa1dab01a81c2
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P05AtanShifted.hi) = q11EdgeS003G004082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P05AtanShifted.lo) = q11EdgeS003G004082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P05AtanValue_exact : atanI q11EdgeS003G004082P05AtanArgument = q11EdgeS003G004082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P05AtanArgument q11EdgeS003G004082P05AtanMagnitude q11EdgeS003G004082P05AtanPositive q11EdgeS003G004082P05AtanValue
    q11EdgeS003G004082P05AtanMagnitude_exact q11EdgeS003G004082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P05AtanArgument = N3.frac (951246685142282934533) (137087423587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt7 : (0 : Int) * 137087423587500000000 ≤ (951246685142282934533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951246685142282934533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P05AtanPositive.lo = N3.frac (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_152d411b95353bce
  have hBridge10 : q11EdgeS003G004082P05AtanPositive.hi = N3.frac (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e4aa1dab01a81c2
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1569737925995 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 668206962887258615646487594549816748572793884744211217100249618105163808621031802402566016640472517600012848234307540407550555141427037063390171322822310651765938243453845504 rfl
  have hInt13 : (1619304025999529133713507105712872177679041498843826313715748795756657157261177339071989126788231016423148350179343468059103845777906630882595657240690404375233094825172671279 : Int) * 1099511627776 < ((1569737925995 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 466022882748754542313082635400946357670272584209710732455710840940146551833187930864487070350453272852769387815892024197143224251722251629588163486896473348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P05AtanPositive.lo) = N3.frac (1569737925995) 1099511627776 := root129_rdn_cert (1569737925995 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1569737925997 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 693680410071714608082358790048333920617901694663752161943635608116095495203226091468827785612776070903031920999240453960618262604650520423489797520219745508716702187957256191 rfl
  have hInt17 : (1619304026000583877713955941172114797501812147267190508937981627499096447552487148732583104050203516237988934386680375069293827732731684760731800827482534348458401481828984017 : Int) * 1099511627776 ≤ (1569737925997 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 440549435564298549877211439902429185625164774290169787612324850929214865250993641798225301378149719549750315050959110644075516788498768269488537289499038491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G004082P05AtanPositive.hi) = N3.frac (1569737925997) 1099511627776 := root129_rup_cert (1569737925997 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P05AtanValue.lo = N3.frac (1569737925995) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082P05AtanValue.hi = N3.frac (1569737925997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1569737925995 : Int) * 1099511627776 = (1569737925995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P05AtanPositive.lo) = q11EdgeS003G004082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1569737925997 : Int) * 1099511627776 = (1569737925997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P05AtanPositive.hi) = q11EdgeS003G004082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P05 : EV := ⟨⟨((-618665974747 : Rat) / 1099511627776), ((-77333246843 : Rat) / 137438953472)⟩, ⟨((231539260517 : Rat) / 549755813888), ((463078521035 : Rat) / 1099511627776)⟩, ⟨((1569737925995 : Rat) / 1099511627776), ((1569737925997 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082P05AtU_exact : edge q11EdgeS003G004082P05U q11EdgeS003G004082Y = q11EdgeS003G004082P05 := by
  refine q11Edge082_exact q11EdgeS003G004082P05U q11EdgeS003G004082Y q11EdgeS003G004082P05LogArgument q11EdgeS003G004082P05AtanArgument q11EdgeS003G004082P05LogValue q11EdgeS003G004082P05AtanValue q11EdgeS003G004082P05
    q11EdgeS003G004082P05LogArgument_exact q11EdgeS003G004082P05AtanArgument_exact q11EdgeS003G004082P05LogValue_exact q11EdgeS003G004082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P05U = N3.frac (951246685142282934533) (630733822529962022500) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (630733822529962022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630733822529962022499 rfl
  have hInt18 : (0 : Int) * 630733822529962022500 ≤ (951246685142282934533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951246685142282934533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P05LogValue.lo = N3.frac (231539260517) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G004082P05LogValue.hi = N3.frac (463078521035) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (231539260517 : Int) * (549755813888 : Int) = (231539260517 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.lo) = N3.frac (231539260517) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (463078521035 : Int) * (1099511627776 : Int) = (463078521035 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.hi) = N3.frac (463078521035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P05AtanValue.lo = N3.frac (1569737925995) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082P05AtanValue.hi = N3.frac (1569737925997) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((231539260517 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-318216553371 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.lo) - (1 : Rat)) = N3.frac (-318216553371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (951246685142282934533 : Int) * (-318216553371 : Int) * (346749585951648622945218068480000 : Int) = (-302702441551566110165602893460743 : Int) * 630733822529962022500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302702441551566110165602893460743) (346749585951648622945218068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1569737925995 : Int) * (4334369824395607786815225856 : Int) = (1344945799889001827544140625 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.lo) = N3.frac (1344945799889001827544140625) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302702441551566110165602893460743 : Int) * 4334369824395607786815225856 + (1344945799889001827544140625 : Int) * 346749585951648622945218068480000) * (346749585951648622945218068480000 : Int) = (-195106777560445963962071643460743 : Int) * 346749585951648622945218068480000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.lo)) = N3.frac (-195106777560445963962071643460743) (346749585951648622945218068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((463078521035 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-636433106741 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.hi) - (1 : Rat)) = N3.frac (-636433106741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (951246685142282934533 : Int) * (-636433106741 : Int) * (693499171903297245890436136960000 : Int) = (-605404883102180973646063503986953 : Int) * 630733822529962022500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.hi) - (1 : Rat))) = N3.frac (-605404883102180973646063503986953) (693499171903297245890436136960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1569737925997 : Int) * (4334369824395607786815225856 : Int) = (1344945799890715420338984375 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.hi) = N3.frac (1344945799890715420338984375) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-605404883102180973646063503986953 : Int) * 4334369824395607786815225856 + (1344945799890715420338984375 : Int) * 693499171903297245890436136960000) * (693499171903297245890436136960000 : Int) = (-390213555119666506391826003986953 : Int) * 693499171903297245890436136960000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.hi)) = N3.frac (-390213555119666506391826003986953) (693499171903297245890436136960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346749585951648622945218068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-618665974747 : Int) * 346749585951648622945218068480000 ≤ (-195106777560445963962071643460743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279460857616779292002754790162432 rfl
  have hInt80 : (-195106777560445963962071643460743 : Int) * 1099511627776 < ((-618665974747 : Int)+1) * 346749585951648622945218068480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67288728334869330942463278317567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.lo))) = N3.frac (-618665974747) 1099511627776 := root129_rdn_cert (-618665974747 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693499171903297245890436136960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-618665974744 : Int)-1) * 693499171903297245890436136960000 < (-390213555119666506391826003986953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519288595136900040870562178793471 rfl
  have hInt84 : (-390213555119666506391826003986953 : Int) * 1099511627776 ≤ (-618665974744 : Int) * 693499171903297245890436136960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174210576766397205019873958166528 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.hi))) = N3.frac (-618665974744) 1099511627776 := root129_rup_cert (-618665974744 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P05.g.lo = N3.frac (-618665974747) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-618665974747 : Int) * 1099511627776 = (-618665974747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.lo))) = q11EdgeS003G004082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P05.g.hi = N3.frac (-77333246843) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-618665974744 : Int) * 137438953472 = (-77333246843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P05AtanValue.hi))) = q11EdgeS003G004082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P05.l.lo = N3.frac (231539260517) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (231539260517 : Int) * 549755813888 = (231539260517 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.lo) = q11EdgeS003G004082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P05.l.hi = N3.frac (463078521035) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (463078521035 : Int) * 1099511627776 = (463078521035 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P05LogValue.hi) = q11EdgeS003G004082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P05.a.lo = N3.frac (1569737925995) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1569737925995 : Int) * 1099511627776 = (1569737925995 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082P05AtanValue.lo = q11EdgeS003G004082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P05.a.hi = N3.frac (1569737925997) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1569737925997 : Int) * 1099511627776 = (1569737925997 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082P05AtanValue.hi = q11EdgeS003G004082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P05_exact : edge (q11EdgeS003G004082X - pinnedEdge 5) q11EdgeS003G004082Y = q11EdgeS003G004082P05 := by
  rw [q11EdgeS003G004082P05U_exact]
  exact q11EdgeS003G004082P05AtU_exact

end Li2Lean.P0.Q11Data
end
