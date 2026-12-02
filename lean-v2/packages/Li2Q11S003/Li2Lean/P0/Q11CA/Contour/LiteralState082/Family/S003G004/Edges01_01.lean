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
def q11EdgeS003G004082P01U : Rat := ((1266613596407263945783 : Rat) / 630733822529962022500)
def q11EdgeS003G004082P01LogArgument : Rat := ((1623102964309601969314729502870738363483089 : Rat) / 397825154883257628213409735292290506250000)
def q11EdgeS003G004082P01AtanArgument : Rat := ((1266613596407263945783 : Rat) / 137087423587500000000)
theorem q11EdgeS003G004082P01U_exact : q11EdgeS003G004082X - pinnedEdge 1 = q11EdgeS003G004082P01U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (12 : Int) * 1261467645059924045000) * (630733822529962022500 : Int) = (1266613596407263945783 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 1) = N3.frac (1266613596407263945783) (630733822529962022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P01U = N3.frac (1266613596407263945783) (630733822529962022500) := rfl
  have hInt9 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1266613596407263945783 : Int) * 630733822529962022500 = (1266613596407263945783 : Int) * 630733822529962022500 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 1) = q11EdgeS003G004082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P01LogArgument_exact : q11EdgeS003G004082P01U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P01LogArgument := by
  have hBridge1 : q11EdgeS003G004082P01U = N3.frac (1266613596407263945783) (630733822529962022500) := rfl
  have hInt2 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266613596407263945783 : Int) * (1266613596407263945783 : Int) * (397825154883257628213409735292290506250000 : Int) = (1604310002603743317944573252870738363483089 : Int) * 630733822529962022500 * 630733822529962022500 := rfl
  have hBridge6 : (q11EdgeS003G004082P01U * q11EdgeS003G004082P01U) = N3.frac (1604310002603743317944573252870738363483089) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01U ^ 2) = (q11EdgeS003G004082P01U * q11EdgeS003G004082P01U) := pow_two q11EdgeS003G004082P01U
  have hBridge8 : (q11EdgeS003G004082P01U ^ 2) = N3.frac (1604310002603743317944573252870738363483089) (397825154883257628213409735292290506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1604310002603743317944573252870738363483089 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 397825154883257628213409735292290506250000) * (397825154883257628213409735292290506250000 : Int) = (1623102964309601969314729502870738363483089 : Int) * 397825154883257628213409735292290506250000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P01U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (1623102964309601969314729502870738363483089) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P01LogArgument = N3.frac (1623102964309601969314729502870738363483089) (397825154883257628213409735292290506250000) := rfl
  have hInt23 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1623102964309601969314729502870738363483089 : Int) * 397825154883257628213409735292290506250000 = (1623102964309601969314729502870738363483089 : Int) * 397825154883257628213409735292290506250000 := rfl
  have hBridge26 : ((q11EdgeS003G004082P01U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P01AtanArgument_exact : q11EdgeS003G004082P01U / q11EdgeS003G004082Y = q11EdgeS003G004082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P01U = N3.frac (1266613596407263945783) (630733822529962022500) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1266613596407263945783 : Int) * 252293529011984809 * (137087423587500000000 : Int) = (1266613596407263945783 : Int) * 630733822529962022500 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P01U / q11EdgeS003G004082Y) = N3.frac (1266613596407263945783) (137087423587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P01AtanArgument = N3.frac (1266613596407263945783) (137087423587500000000) := rfl
  have hInt10 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266613596407263945783 : Int) * 137087423587500000000 = (1266613596407263945783 : Int) * 137087423587500000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P01U / q11EdgeS003G004082Y) = q11EdgeS003G004082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P01LogK : Int := 2
def q11EdgeS003G004082P01LogDown : Rat := ((280371376789 : Rat) / 274877906944)
def q11EdgeS003G004082P01LogUp : Rat := ((1121485507157 : Rat) / 1099511627776)
def q11EdgeS003G004082P01LogY : Rat := ((5493469845 : Rat) / 555249283733)
theorem q11EdgeS003G004082P01LogK_exact : logRed q11EdgeS003G004082P01LogArgument = q11EdgeS003G004082P01LogK := by
  have hBridge1 : q11EdgeS003G004082P01LogArgument = N3.frac (1623102964309601969314729502870738363483089) (397825154883257628213409735292290506250000) := rfl
  have hInt2 : (397825154883257628213409735292290506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (131060242735874426988456428919260054679809 : Int) * 1623102964309601969314729502870738363483089 + (-534717993260526744712405878124700656141981 : Int) * 397825154883257628213409735292290506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P01LogArgument.num = (1623102964309601969314729502870738363483089 : Int) ∧ q11EdgeS003G004082P01LogArgument.den = (397825154883257628213409735292290506250000 : Nat) := N3.canonical hInt2 (131060242735874426988456428919260054679809) (-534717993260526744712405878124700656141981) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1623102964309601969314729502870738363483089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1623102964309601969314729502870738363483089 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1623102964309601969314729502870738363483089 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397825154883257628213409735292290506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397825154883257628213409735292290506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397825154883257628213409735292290506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1623102964309601969314729502870738363483089 : Int) * 1 * (1591300619533030512853638941169162025000000 : Int) = (1623102964309601969314729502870738363483089 : Int) * 397825154883257628213409735292290506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P01LogArgument / pow2z (2 : Int)) = N3.frac (1623102964309601969314729502870738363483089) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1623102964309601969314729502870738363483089 : Int) * 3 ≤ (4 : Int) * 1591300619533030512853638941169162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1495893585203316143470367256064433009550733 rfl
  have hBridge42 : (q11EdgeS003G004082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt45 : (2 : Int) * 1591300619533030512853638941169162025000000 ≤ (1623102964309601969314729502870738363483089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1686707653862744882236910626273891040449267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1623102964309601969314729502870738363483089 : Int) - (Nat.log2 397825154883257628213409735292290506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G004082P01LogDown_exact : rdn (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK) = q11EdgeS003G004082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogArgument = N3.frac (1623102964309601969314729502870738363483089) (397825154883257628213409735292290506250000) := rfl
  have hInt10 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1623102964309601969314729502870738363483089 : Int) * 1 * (1591300619533030512853638941169162025000000 : Int) = (1623102964309601969314729502870738363483089 : Int) * 397825154883257628213409735292290506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK) = N3.frac (1623102964309601969314729502870738363483089) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1591300619533030512853638941169162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1121485507156 : Int) * 1591300619533030512853638941169162025000000 ≤ (1623102964309601969314729502870738363483089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443568706607394217328281757640592538680064 rfl
  have hInt18 : (1623102964309601969314729502870738363483089 : Int) * 1099511627776 < ((1121485507156 : Int)+1) * 1591300619533030512853638941169162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147731912925636295525357183528569486319935 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK)) = N3.frac (1121485507156) 1099511627776 := root129_rdn_cert (1121485507156 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P01LogDown = N3.frac (280371376789) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121485507156 : Int) * 274877906944 = (280371376789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK)) = q11EdgeS003G004082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P01LogUp_exact : rup (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK) = q11EdgeS003G004082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogArgument = N3.frac (1623102964309601969314729502870738363483089) (397825154883257628213409735292290506250000) := rfl
  have hInt10 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1623102964309601969314729502870738363483089 : Int) * 1 * (1591300619533030512853638941169162025000000 : Int) = (1623102964309601969314729502870738363483089 : Int) * 397825154883257628213409735292290506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK) = N3.frac (1623102964309601969314729502870738363483089) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1591300619533030512853638941169162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1121485507157 : Int)-1) * 1591300619533030512853638941169162025000000 < (1623102964309601969314729502870738363483089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443568706607394217328281757640592538680063 rfl
  have hInt18 : (1623102964309601969314729502870738363483089 : Int) * 1099511627776 ≤ (1121485507157 : Int) * 1591300619533030512853638941169162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147731912925636295525357183528569486319936 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK)) = N3.frac (1121485507157) 1099511627776 := root129_rup_cert (1121485507157 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P01LogUp = N3.frac (1121485507157) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121485507157 : Int) * 1099511627776 = (1121485507157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P01LogArgument / pow2z q11EdgeS003G004082P01LogK)) = q11EdgeS003G004082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P01LogY_exact : logCoordinate q11EdgeS003G004082P01LogDown = q11EdgeS003G004082P01LogY := by
  have hBridge1 : q11EdgeS003G004082P01LogDown = N3.frac (280371376789) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((280371376789 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (5493469845 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P01LogDown - (1 : Rat)) = N3.frac (5493469845) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((280371376789 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (555249283733 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P01LogDown + (1 : Rat)) = N3.frac (555249283733) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5493469845 : Int) * 274877906944 * (555249283733 : Int) = (5493469845 : Int) * 274877906944 * (555249283733 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P01LogDown - (1 : Rat)) / (q11EdgeS003G004082P01LogDown + (1 : Rat))) = N3.frac (5493469845) (555249283733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P01LogDown = ((q11EdgeS003G004082P01LogDown - (1 : Rat)) / (q11EdgeS003G004082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P01LogDown = N3.frac (5493469845) (555249283733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt23 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5493469845 : Int) * 555249283733 = (5493469845 : Int) * 555249283733 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P01LogDown = q11EdgeS003G004082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P01LogH0 : Rat := ((214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548 : Rat) / 214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573)
def q11EdgeS003G004082P01LogH1 : Rat := ((695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477 : Rat) / 2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871)
def q11EdgeS003G004082P01LogH2 : Rat := ((2256571679600977272192472712312802267667220842399840798588984776118606688 : Rat) / 11282069517403036359189485081702320597045692287468259374130006471061289065)
def q11EdgeS003G004082P01LogH3 : Rat := ((1045629382699598119502137422810240891839714049031 : Rat) / 7318848428303417725101967025189754715358029421117)
def q11EdgeS003G004082P01LogH4 : Rat := ((3391591041844546241484404 : Rat) / 30521874941514944303113611)
def q11EdgeS003G004082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P01LogP1 : Rat := ((30178210937924324025 : Rat) / 308301767086009538415289)
def q11EdgeS003G004082P01LogP2 : Rat := ((910724415413855308771028097753192200625 : Rat) / 95049979588356074351973597729737074225428953521)
def q11EdgeS003G004082P01LogP3 : Rat := ((27484033514677144117810458948120544490267797307105307515625 : Rat) / 29304076668579315218673987225200832719599200746670803569168847976782569)
def q11EdgeS003G004082P01LogP4 : Rat := ((829418960830908493121554083147640568932618778620620442813570412332330250390625 : Rat) / 9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441)
def q11EdgeS003G004082P01LogP5 : Rat := ((25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625 : Rat) / 2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449)
def q11EdgeS003G004082P01LogP6 : Rat := ((755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625 : Rat) / 858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761)
theorem q11EdgeS003G004082P01LogH6_exact : hsum (q11EdgeS003G004082P01LogY ^ 2) 6 0 = q11EdgeS003G004082P01LogH6 := by
  have hBridge1 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt2 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge6 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge8 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P01LogH5_exact : hsum (q11EdgeS003G004082P01LogY ^ 2) 5 1 = q11EdgeS003G004082P01LogH5 := by
  have hBridge1 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt2 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge6 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge8 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30178210937924324025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 308301767086009538415289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH6)) = q11EdgeS003G004082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 5 0 q11EdgeS003G004082P01LogH6 q11EdgeS003G004082P01LogH5 q11EdgeS003G004082P01LogH6_exact hBridge32
theorem q11EdgeS003G004082P01LogH4_exact : hsum (q11EdgeS003G004082P01LogY ^ 2) 4 2 = q11EdgeS003G004082P01LogH4 := by
  have hBridge1 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt2 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge6 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge8 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogH4 = N3.frac (3391591041844546241484404) (30521874941514944303113611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3391319437946104922568179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30178210937924324025 : Int) * (1 : Int) * (3391319437946104922568179 : Int) = (30178210937924324025 : Int) * 308301767086009538415289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH5) = N3.frac (30178210937924324025) (3391319437946104922568179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3391319437946104922568179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30521874941514944303113611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3391319437946104922568179 + (30178210937924324025 : Int) * 9) * (30521874941514944303113611 : Int) = (3391591041844546241484404 : Int) * 9 * 3391319437946104922568179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH5)) = N3.frac (3391591041844546241484404) (30521874941514944303113611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30521874941514944303113611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30521874941514944303113611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3391591041844546241484404 : Int) * 30521874941514944303113611 = (3391591041844546241484404 : Int) * 30521874941514944303113611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH5)) = q11EdgeS003G004082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 4 1 q11EdgeS003G004082P01LogH5 q11EdgeS003G004082P01LogH4 q11EdgeS003G004082P01LogH5_exact hBridge32
theorem q11EdgeS003G004082P01LogH3_exact : hsum (q11EdgeS003G004082P01LogY ^ 2) 3 3 = q11EdgeS003G004082P01LogH3 := by
  have hBridge1 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt2 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge6 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge8 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogH3 = N3.frac (1045629382699598119502137422810240891839714049031) (7318848428303417725101967025189754715358029421117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P01LogH4 = N3.frac (3391591041844546241484404) (30521874941514944303113611) := rfl
  have hInt19 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30521874941514944303113611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1045549775471916817871709575027107816479718488731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30178210937924324025 : Int) * (3391591041844546241484404 : Int) * (1045549775471916817871709575027107816479718488731 : Int) = (11372461097328804346835397590439337142222900 : Int) * 308301767086009538415289 * 30521874941514944303113611 := rfl
  have hBridge23 : ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH4) = N3.frac (11372461097328804346835397590439337142222900) (1045549775471916817871709575027107816479718488731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1045549775471916817871709575027107816479718488731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7318848428303417725101967025189754715358029421117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1045549775471916817871709575027107816479718488731 + (11372461097328804346835397590439337142222900 : Int) * 7) * (7318848428303417725101967025189754715358029421117 : Int) = (1045629382699598119502137422810240891839714049031 : Int) * 7 * 1045549775471916817871709575027107816479718488731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH4)) = N3.frac (1045629382699598119502137422810240891839714049031) (7318848428303417725101967025189754715358029421117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7318848428303417725101967025189754715358029421117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7318848428303417725101967025189754715358029421117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1045629382699598119502137422810240891839714049031 : Int) * 7318848428303417725101967025189754715358029421117 = (1045629382699598119502137422810240891839714049031 : Int) * 7318848428303417725101967025189754715358029421117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH4)) = q11EdgeS003G004082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 3 2 q11EdgeS003G004082P01LogH4 q11EdgeS003G004082P01LogH3 q11EdgeS003G004082P01LogH4_exact hBridge32
theorem q11EdgeS003G004082P01LogH2_exact : hsum (q11EdgeS003G004082P01LogY ^ 2) 2 4 = q11EdgeS003G004082P01LogH2 := by
  have hBridge1 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt2 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge6 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge8 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogH2 = N3.frac (2256571679600977272192472712312802267667220842399840798588984776118606688) (11282069517403036359189485081702320597045692287468259374130006471061289065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P01LogH3 = N3.frac (1045629382699598119502137422810240891839714049031) (7318848428303417725101967025189754715358029421117) := rfl
  have hInt19 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7318848428303417725101967025189754715358029421117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2256413903480607271837897016340464119409138457493651874826001294212257813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30178210937924324025 : Int) * (1045629382699598119502137422810240891839714049031 : Int) * (2256413903480607271837897016340464119409138457493651874826001294212257813 : Int) = (31555224074000070915139194467629651616476981237784752596696381269775 : Int) * 308301767086009538415289 * 7318848428303417725101967025189754715358029421117 := rfl
  have hBridge23 : ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH3) = N3.frac (31555224074000070915139194467629651616476981237784752596696381269775) (2256413903480607271837897016340464119409138457493651874826001294212257813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2256413903480607271837897016340464119409138457493651874826001294212257813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11282069517403036359189485081702320597045692287468259374130006471061289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2256413903480607271837897016340464119409138457493651874826001294212257813 + (31555224074000070915139194467629651616476981237784752596696381269775 : Int) * 5) * (11282069517403036359189485081702320597045692287468259374130006471061289065 : Int) = (2256571679600977272192472712312802267667220842399840798588984776118606688 : Int) * 5 * 2256413903480607271837897016340464119409138457493651874826001294212257813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH3)) = N3.frac (2256571679600977272192472712312802267667220842399840798588984776118606688) (11282069517403036359189485081702320597045692287468259374130006471061289065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11282069517403036359189485081702320597045692287468259374130006471061289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11282069517403036359189485081702320597045692287468259374130006471061289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2256571679600977272192472712312802267667220842399840798588984776118606688 : Int) * 11282069517403036359189485081702320597045692287468259374130006471061289065 = (2256571679600977272192472712312802267667220842399840798588984776118606688 : Int) * 11282069517403036359189485081702320597045692287468259374130006471061289065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH3)) = q11EdgeS003G004082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 2 3 q11EdgeS003G004082P01LogH3 q11EdgeS003G004082P01LogH2 q11EdgeS003G004082P01LogH3_exact hBridge32
theorem q11EdgeS003G004082P01LogH1_exact : hsum (q11EdgeS003G004082P01LogY ^ 2) 1 5 = q11EdgeS003G004082P01LogH1 := by
  have hBridge1 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt2 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge6 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge8 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogH1 = N3.frac (695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477) (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P01LogH2 = N3.frac (2256571679600977272192472712312802267667220842399840798588984776118606688) (11282069517403036359189485081702320597045692287468259374130006471061289065) := rfl
  have hInt19 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11282069517403036359189485081702320597045692287468259374130006471061289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (695656393720511790452880484674568808195246566027919099684082353110625351954669190905134728902957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30178210937924324025 : Int) * (2256571679600977272192472712312802267667220842399840798588984776118606688 : Int) * (695656393720511790452880484674568808195246566027919099684082353110625351954669190905134728902957 : Int) = (13619859228708895105831418336391746182276192390716904368929565208940003497985724213448815840 : Int) * 308301767086009538415289 * 11282069517403036359189485081702320597045692287468259374130006471061289065 := rfl
  have hBridge23 : ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH2) = N3.frac (13619859228708895105831418336391746182276192390716904368929565208940003497985724213448815840) (695656393720511790452880484674568808195246566027919099684082353110625351954669190905134728902957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (695656393720511790452880484674568808195246566027919099684082353110625351954669190905134728902957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 695656393720511790452880484674568808195246566027919099684082353110625351954669190905134728902957 + (13619859228708895105831418336391746182276192390716904368929565208940003497985724213448815840 : Int) * 3) * (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 : Int) = (695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477 : Int) * 3 * 695656393720511790452880484674568808195246566027919099684082353110625351954669190905134728902957 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH2)) = N3.frac (695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477) (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477 : Int) * 2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 = (695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477 : Int) * 2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH2)) = q11EdgeS003G004082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 1 4 q11EdgeS003G004082P01LogH2 q11EdgeS003G004082P01LogH1 q11EdgeS003G004082P01LogH2_exact hBridge32
theorem q11EdgeS003G004082P01LogH0_exact : hsum (q11EdgeS003G004082P01LogY ^ 2) 0 6 = q11EdgeS003G004082P01LogH0 := by
  have hBridge1 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt2 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge6 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge8 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P01LogH0 = N3.frac (214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548) (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P01LogH1 = N3.frac (695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477) (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871) := rfl
  have hInt19 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30178210937924324025 : Int) * (695697253298197917138197978929577983433793394605091250397189141806252171965163148077775075350477 : Int) * (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) = (6998299486322528463573540270739893829862387116556209600046416727791498649073247358688631355460228060086526728769975 : Int) * 308301767086009538415289 * 2086969181161535371358641454023706424585739698083757299052247059331876055864007572715404186708871 := rfl
  have hBridge23 : ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH1) = N3.frac (6998299486322528463573540270739893829862387116556209600046416727791498649073247358688631355460228060086526728769975) (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 + (6998299486322528463573540270739893829862387116556209600046416727791498649073247358688631355460228060086526728769975 : Int) * 1) * (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) = (214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548 : Int) * 1 * 214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH1)) = N3.frac (214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548) (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548 : Int) * 214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 = (214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548 : Int) * 214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P01LogY ^ 2) * q11EdgeS003G004082P01LogH1)) = q11EdgeS003G004082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 0 5 q11EdgeS003G004082P01LogH1 q11EdgeS003G004082P01LogH0 q11EdgeS003G004082P01LogH1_exact hBridge32
theorem q11EdgeS003G004082P01LogP0_exact : (q11EdgeS003G004082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P01LogP0 := by
  have hBridge1 : q11EdgeS003G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P01LogP1_exact : (q11EdgeS003G004082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P01LogP1 := by
  have hBridge1 : q11EdgeS003G004082P01LogP1 = N3.frac (30178210937924324025) (308301767086009538415289) := rfl
  have hBridge2 : q11EdgeS003G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt4 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge8 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge10 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30178210937924324025 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 1 * 308301767086009538415289 := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogP0 * (q11EdgeS003G004082P01LogY ^ 2)) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30178210937924324025 : Int) * 308301767086009538415289 = (30178210937924324025 : Int) * 308301767086009538415289 := rfl
  have hBridge19 : (q11EdgeS003G004082P01LogP0 * (q11EdgeS003G004082P01LogY ^ 2)) = q11EdgeS003G004082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 0 q11EdgeS003G004082P01LogP0 q11EdgeS003G004082P01LogP1 q11EdgeS003G004082P01LogP0_exact hBridge19
theorem q11EdgeS003G004082P01LogP2_exact : (q11EdgeS003G004082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P01LogP2 := by
  have hBridge1 : q11EdgeS003G004082P01LogP2 = N3.frac (910724415413855308771028097753192200625) (95049979588356074351973597729737074225428953521) := rfl
  have hBridge2 : q11EdgeS003G004082P01LogP1 = N3.frac (30178210937924324025) (308301767086009538415289) := rfl
  have hBridge3 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt4 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge8 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge10 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge9.trans hBridge8
  have hInt11 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95049979588356074351973597729737074225428953521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30178210937924324025 : Int) * (30178210937924324025 : Int) * (95049979588356074351973597729737074225428953521 : Int) = (910724415413855308771028097753192200625 : Int) * 308301767086009538415289 * 308301767086009538415289 := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogP1 * (q11EdgeS003G004082P01LogY ^ 2)) = N3.frac (910724415413855308771028097753192200625) (95049979588356074351973597729737074225428953521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95049979588356074351973597729737074225428953521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95049979588356074351973597729737074225428953521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (910724415413855308771028097753192200625 : Int) * 95049979588356074351973597729737074225428953521 = (910724415413855308771028097753192200625 : Int) * 95049979588356074351973597729737074225428953521 := rfl
  have hBridge19 : (q11EdgeS003G004082P01LogP1 * (q11EdgeS003G004082P01LogY ^ 2)) = q11EdgeS003G004082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 1 q11EdgeS003G004082P01LogP1 q11EdgeS003G004082P01LogP2 q11EdgeS003G004082P01LogP1_exact hBridge19
theorem q11EdgeS003G004082P01LogP3_exact : (q11EdgeS003G004082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P01LogP3 := by
  have hBridge1 : q11EdgeS003G004082P01LogP3 = N3.frac (27484033514677144117810458948120544490267797307105307515625) (29304076668579315218673987225200832719599200746670803569168847976782569) := rfl
  have hBridge2 : q11EdgeS003G004082P01LogP2 = N3.frac (910724415413855308771028097753192200625) (95049979588356074351973597729737074225428953521) := rfl
  have hBridge3 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt4 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge8 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge10 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge9.trans hBridge8
  have hInt11 : (95049979588356074351973597729737074225428953521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29304076668579315218673987225200832719599200746670803569168847976782569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (910724415413855308771028097753192200625 : Int) * (30178210937924324025 : Int) * (29304076668579315218673987225200832719599200746670803569168847976782569 : Int) = (27484033514677144117810458948120544490267797307105307515625 : Int) * 95049979588356074351973597729737074225428953521 * 308301767086009538415289 := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogP2 * (q11EdgeS003G004082P01LogY ^ 2)) = N3.frac (27484033514677144117810458948120544490267797307105307515625) (29304076668579315218673987225200832719599200746670803569168847976782569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29304076668579315218673987225200832719599200746670803569168847976782569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29304076668579315218673987225200832719599200746670803569168847976782569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27484033514677144117810458948120544490267797307105307515625 : Int) * 29304076668579315218673987225200832719599200746670803569168847976782569 = (27484033514677144117810458948120544490267797307105307515625 : Int) * 29304076668579315218673987225200832719599200746670803569168847976782569 := rfl
  have hBridge19 : (q11EdgeS003G004082P01LogP2 * (q11EdgeS003G004082P01LogY ^ 2)) = q11EdgeS003G004082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 2 q11EdgeS003G004082P01LogP2 q11EdgeS003G004082P01LogP3 q11EdgeS003G004082P01LogP2_exact hBridge19
theorem q11EdgeS003G004082P01LogP4_exact : (q11EdgeS003G004082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P01LogP4 := by
  have hBridge1 : q11EdgeS003G004082P01LogP4 = N3.frac (829418960830908493121554083147640568932618778620620442813570412332330250390625) (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441) := rfl
  have hBridge2 : q11EdgeS003G004082P01LogP3 = N3.frac (27484033514677144117810458948120544490267797307105307515625) (29304076668579315218673987225200832719599200746670803569168847976782569) := rfl
  have hBridge3 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt4 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge8 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge10 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge9.trans hBridge8
  have hInt11 : (29304076668579315218673987225200832719599200746670803569168847976782569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27484033514677144117810458948120544490267797307105307515625 : Int) * (30178210937924324025 : Int) * (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 : Int) = (829418960830908493121554083147640568932618778620620442813570412332330250390625 : Int) * 29304076668579315218673987225200832719599200746670803569168847976782569 * 308301767086009538415289 := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogP3 * (q11EdgeS003G004082P01LogY ^ 2)) = N3.frac (829418960830908493121554083147640568932618778620620442813570412332330250390625) (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (829418960830908493121554083147640568932618778620620442813570412332330250390625 : Int) * 9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 = (829418960830908493121554083147640568932618778620620442813570412332330250390625 : Int) * 9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 := rfl
  have hBridge19 : (q11EdgeS003G004082P01LogP3 * (q11EdgeS003G004082P01LogY ^ 2)) = q11EdgeS003G004082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 3 q11EdgeS003G004082P01LogP3 q11EdgeS003G004082P01LogP4 q11EdgeS003G004082P01LogP3_exact hBridge19
theorem q11EdgeS003G004082P01LogP5_exact : (q11EdgeS003G004082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P01LogP5 := by
  have hBridge1 : q11EdgeS003G004082P01LogP5 = N3.frac (25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625) (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449) := rfl
  have hBridge2 : q11EdgeS003G004082P01LogP4 = N3.frac (829418960830908493121554083147640568932618778620620442813570412332330250390625) (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441) := rfl
  have hBridge3 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt4 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge8 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge10 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge9.trans hBridge8
  have hInt11 : (9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (829418960830908493121554083147640568932618778620620442813570412332330250390625 : Int) * (30178210937924324025 : Int) * (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 : Int) = (25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625 : Int) * 9034498619746906369517928372396997509029176182180767528364705884553575999411288193573178297441 * 308301767086009538415289 := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogP4 * (q11EdgeS003G004082P01LogY ^ 2)) = N3.frac (25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625) (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625 : Int) * 2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 = (25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625 : Int) * 2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 := rfl
  have hBridge19 : (q11EdgeS003G004082P01LogP4 * (q11EdgeS003G004082P01LogY ^ 2)) = q11EdgeS003G004082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 4 q11EdgeS003G004082P01LogP4 q11EdgeS003G004082P01LogP5 q11EdgeS003G004082P01LogP4_exact hBridge19
theorem q11EdgeS003G004082P01LogP6_exact : (q11EdgeS003G004082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P01LogP6 := by
  have hBridge1 : q11EdgeS003G004082P01LogP6 = N3.frac (755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625) (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761) := rfl
  have hBridge2 : q11EdgeS003G004082P01LogP5 = N3.frac (25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625) (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449) := rfl
  have hBridge3 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hInt4 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge8 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge10 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge9.trans hBridge8
  have hInt11 : (2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25030380355869149167053615385251933687497470240949477764287469505165850169182237031935945322265625 : Int) * (30178210937924324025 : Int) * (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 : Int) = (755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625 : Int) * 2785351889204085382603929246456995658845982135703771512888250639764884501510675859872472105640709975422338634223975449 * 308301767086009538415289 := rfl
  have hBridge15 : (q11EdgeS003G004082P01LogP5 * (q11EdgeS003G004082P01LogY ^ 2)) = N3.frac (755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625) (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625 : Int) * 858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 = (755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625 : Int) * 858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 := rfl
  have hBridge19 : (q11EdgeS003G004082P01LogP5 * (q11EdgeS003G004082P01LogY ^ 2)) = q11EdgeS003G004082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01LogY ^ 2) 5 q11EdgeS003G004082P01LogP5 q11EdgeS003G004082P01LogP6 q11EdgeS003G004082P01LogP5_exact hBridge19
def q11EdgeS003G004082P01LogPositive : QI := ⟨((773001977951 : Rat) / 549755813888), ((24156311811 : Rat) / 17179869184)⟩
theorem q11EdgeS003G004082P01LogPositive_exact : logPos q11EdgeS003G004082P01LogArgument q11EdgeS003G004082P01LogK = q11EdgeS003G004082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P01LogArgument q11EdgeS003G004082P01LogK q11EdgeS003G004082P01LogDown q11EdgeS003G004082P01LogUp q11EdgeS003G004082P01LogY q11EdgeS003G004082P01LogH0 q11EdgeS003G004082P01LogP6 q11EdgeS003G004082P01LogPositive
    q11EdgeS003G004082P01LogDown_exact q11EdgeS003G004082P01LogUp_exact q11EdgeS003G004082P01LogY_exact q11EdgeS003G004082P01LogH0_exact q11EdgeS003G004082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P01LogDown = N3.frac (280371376789) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G004082P01LogUp = N3.frac (1121485507157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082P01LogY = N3.frac (5493469845) (555249283733) := rfl
  have hBridge7 : q11EdgeS003G004082P01LogH0 = N3.frac (214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548) (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573) := rfl
  have hBridge8 : q11EdgeS003G004082P01LogP6 = N3.frac (755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625) (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (280371376789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280371376788 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (555249283733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555249283732 rfl
  have hInt15 : (0 : Int) * 555249283733 ≤ (5493469845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5493469845 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G004082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5493469845 : Int) * (214479093768200896988966125517459405624970486836306962701995345678623898114971114457539040765690128335580161361974879548 : Int) * (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 : Int) = (1178234433998539047510836708256648265812398748450221750766951152815871445390946160318534253356544430625689657022243130444445230060 : Int) * 555249283733 * 214472095468714574460502551977188665731140624449190406492395299261896106616322041210180352134334668107520074835246109573 := rfl
  have hBridge21 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0) = N3.frac (1178234433998539047510836708256648265812398748450221750766951152815871445390946160318534253356544430625689657022243130444445230060) (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1178234433998539047510836708256648265812398748450221750766951152815871445390946160318534253356544430625689657022243130444445230060 : Int) * (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 : Int) = (2356468867997078095021673416513296531624797496900443501533902305631742890781892320637068506713088861251379314044486260888890460120 : Int) * 1 * 119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) = N3.frac (2356468867997078095021673416513296531624797496900443501533902305631742890781892320637068506713088861251379314044486260888890460120) (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (476808611864045636336884697272818314690068565052809256562728871064160484438629293462452302423969527396550151247308909160301088958928723853946573283107813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5493469845 : Int) * (755372098235896491451879760216017768872132889570314309001090561341584232644598342864221219699693560516597109619140625 : Int) * (476808611864045636336884697272818314690068565052809256562728871064160484438629293462452302423969527396550151247308909160301088958928723853946573283107813 : Int) = (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125 : Int) * 555249283733 * 858728909397974577390259020011662857062202979605134352802334713613757407336886401498540197350492684451857299461109810483641088960073102239761 := rfl
  have hBridge31 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) = N3.frac (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125) (476808611864045636336884697272818314690068565052809256562728871064160484438629293462452302423969527396550151247308909160301088958928723853946573283107813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (555249283733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5493469845 : Int) * (5493469845 : Int) * (308301767086009538415289 : Int) = (30178210937924324025 : Int) * 555249283733 * 555249283733 := rfl
  have hBridge36 : (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) = N3.frac (30178210937924324025) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G004082P01LogY ^ 2) = (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogY) := pow_two q11EdgeS003G004082P01LogY
  have hBridge38 : (q11EdgeS003G004082P01LogY ^ 2) = N3.frac (30178210937924324025) (308301767086009538415289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 308301767086009538415289 - (30178210937924324025 : Int) * 1) * (308301767086009538415289 : Int) = (308271588875071614091264 : Int) * 1 * 308301767086009538415289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2)) = N3.frac (308271588875071614091264) (308301767086009538415289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (476808611864045636336884697272818314690068565052809256562728871064160484438629293462452302423969527396550151247308909160301088958928723853946573283107813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (308301767086009538415289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (476761939310067579601288607044870616886327216525457789603604595772280336811878561990766517562546955564005600841679244084947692351503674768136635456421888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (308271588875071614091264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125 : Int) * 308301767086009538415289 * (476761939310067579601288607044870616886327216525457789603604595772280336811878561990766517562546955564005600841679244084947692351503674768136635456421888 : Int) = (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125 : Int) * 476808611864045636336884697272818314690068565052809256562728871064160484438629293462452302423969527396550151247308909160301088958928723853946573283107813 * (308271588875071614091264 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))) = N3.frac (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125) (476761939310067579601288607044870616886327216525457789603604595772280336811878561990766517562546955564005600841679244084947692351503674768136635456421888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (476761939310067579601288607044870616886327216525457789603604595772280336811878561990766517562546955564005600841679244084947692351503674768136635456421888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125 : Int) * (238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 : Int) = (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125 : Int) * 1 * 476761939310067579601288607044870616886327216525457789603604595772280336811878561990766517562546955564005600841679244084947692351503674768136635456421888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2)))) = N3.frac (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125) (238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G004082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G004082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G004082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G004082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1121485507157 : Int) * 274877906944 - (280371376789 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G004082P01LogUp - q11EdgeS003G004082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1121485507156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (280371376789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1121485507156 : Int) = (1 : Int) * 1099511627776 * (280371376789 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G004082P01LogUp - q11EdgeS003G004082P01LogDown) / q11EdgeS003G004082P01LogDown) = N3.frac (1) (1121485507156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2356468867997078095021673416513296531624797496900443501533902305631742890781892320637068506713088861251379314044486260888890460120 : Int) * 238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 - (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125 : Int) * 119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009) * (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) = (51888028719435761399025883582068136864839289747360089763673644352495996739005635951073784886701024318899007099025971890231586284807398815448011559400745 : Int) * 119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 * 238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) = N3.frac (51888028719435761399025883582068136864839289747360089763673644352495996739005635951073784886701024318899007099025971890231586284807398815448011559400745) (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G004082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((51888028719435761399025883582068136864839289747360089763673644352495996739005635951073784886701024318899007099025971890231586284807398815448011559400745 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384) * (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 : Int) = (1758106309443069392102787141469675276861603415815612291182888944588588849742988379052493211415785018807714382469873731820937334654056014003077052078056755035976695086653 : Int) * 2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) + ((q11EdgeS003G004082P01LogK : Rat) * L2.lo)) = N3.frac (1758106309443069392102787141469675276861603415815612291182888944588588849742988379052493211415785018807714382469873731820937334654056014003077052078056755035976695086653) (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2356468867997078095021673416513296531624797496900443501533902305631742890781892320637068506713088861251379314044486260888890460120 : Int) * 238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 + (4149613843413275072332201731312524299283241689687236663669503070844115726560565598661570199829386530438608843706908458251953125 : Int) * 119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009) * (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) = (51888028719435761399025974873572691956890881055798178639208228583813169858212236680141343457247008651342177653570368136735255934201960367434093102369495 : Int) * 119085477389719362379411936884552609602221794478511320856637602826663996778174215628813149030339042263210800183188960323183084476009 * 238380969655033789800644303522435308443163608262728894801802297886140168405939280995383258781273477782002800420839622042473846175751837384068317728210944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) = N3.frac (51888028719435761399025974873572691956890881055798178639208228583813169858212236680141343457247008651342177653570368136735255934201960367434093102369495) (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1121485507156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((51888028719435761399025974873572691956890881055798178639208228583813169858212236680141343457247008651342177653570368136735255934201960367434093102369495 : Int) * 1121485507156 + (1 : Int) * 2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384) * (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) = (51888028721773901882762624510315764014633370591034741730516294859676123954963592213594635446806800881651116160141578242978855447693676657467756881119959 : Int) * 2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 * 1121485507156 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) + ((q11EdgeS003G004082P01LogUp - q11EdgeS003G004082P01LogDown) / q11EdgeS003G004082P01LogDown)) = N3.frac (51888028721773901882762624510315764014633370591034741730516294859676123954963592213594635446806800881651116160141578242978855447693676657467756881119959) (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G004082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((51888028721773901882762624510315764014633370591034741730516294859676123954963592213594635446806800881651116160141578242978855447693676657467756881119959 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384) * (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 : Int) = (1758106309444184304369032564910922439931046286681037510123906214623836730154898248635630692277943050626414477052576188707205631264003575995223625115006749324635553857987 : Int) * 2622190666205371687807087338746788392874799690890017842819825276747541852465332090949215846594008255602030804629235842467212307933270211224751495010320384 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) + ((q11EdgeS003G004082P01LogUp - q11EdgeS003G004082P01LogDown) / q11EdgeS003G004082P01LogDown)) + ((q11EdgeS003G004082P01LogK : Rat) * L2.hi)) = N3.frac (1758106309444184304369032564910922439931046286681037510123906214623836730154898248635630692277943050626414477052576188707205631264003575995223625115006749324635553857987) (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1546003955902 : Int) * 1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 ≤ (1758106309443069392102787141469675276861603415815612291182888944588588849742988379052493211415785018807714382469873731820937334654056014003077052078056755035976695086653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468956981224246905648478815445147817795490960149756727924649064899970098261803414175716197074109743434240938014085692412197292810521975210684940135221456726661401673728 rfl
  have hInt114 : (1758106309443069392102787141469675276861603415815612291182888944588588849742988379052493211415785018807714382469873731820937334654056014003077052078056755035976695086653 : Int) * 1099511627776 < ((1546003955902 : Int)+1) * 1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781400964315881653372082087506468656773257366576211558026882000443668251493165272380725990518400601834976936812934877611917462788151946004730773656778543273338598326271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) + ((q11EdgeS003G004082P01LogK : Rat) * L2.lo))) = N3.frac (1546003955902) 1099511627776 := root129_rdn_cert (1546003955902 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1546003955904 : Int)-1) * 1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 < (1758106309444184304369032564910922439931046286681037510123906214623836730154898248635630692277943050626414477052576188707205631264003575995223625115006749324635553857987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444458036371052974423973678518774813908990949662873951756263886909137830862196871566699454612942109157360887282380430254308977199595902232229240980426480358603108646911 rfl
  have hInt118 : (1758106309444184304369032564910922439931046286681037510123906214623836730154898248635630692277943050626414477052576188707205631264003575995223625115006749324635553857987 : Int) * 1099511627776 ≤ (1546003955904 : Int) * 1250357945540128559020560902951616474568748326725968285951531065343638349754968686556442187592510345269217874827020570024114755598673921215415713792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805899909169075584596587224432841660659757377063094334195267178434500518892771814989742732979568236111856987544640139769805778399078018983186472811573519641396891353088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) + ((q11EdgeS003G004082P01LogUp - q11EdgeS003G004082P01LogDown) / q11EdgeS003G004082P01LogDown)) + ((q11EdgeS003G004082P01LogK : Rat) * L2.hi))) = N3.frac (1546003955904) 1099511627776 := root129_rup_cert (1546003955904 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G004082P01LogPositive.lo = N3.frac (773001977951) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G004082P01LogPositive.hi = N3.frac (24156311811) (17179869184) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1546003955902 : Int) * 549755813888 = (773001977951 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) + ((q11EdgeS003G004082P01LogK : Rat) * L2.lo))) = q11EdgeS003G004082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1546003955904 : Int) * 17179869184 = (24156311811 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P01LogY * q11EdgeS003G004082P01LogP6) / ((1 : Rat) - (q11EdgeS003G004082P01LogY ^ 2))))) + ((q11EdgeS003G004082P01LogUp - q11EdgeS003G004082P01LogDown) / q11EdgeS003G004082P01LogDown)) + ((q11EdgeS003G004082P01LogK : Rat) * L2.hi))) = q11EdgeS003G004082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G004082P01LogValue : QI := ⟨((773001977951 : Rat) / 549755813888), ((24156311811 : Rat) / 17179869184)⟩
theorem q11EdgeS003G004082P01LogValue_exact : logI q11EdgeS003G004082P01LogArgument = q11EdgeS003G004082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P01LogArgument q11EdgeS003G004082P01LogK q11EdgeS003G004082P01LogPositive q11EdgeS003G004082P01LogValue q11EdgeS003G004082P01LogK_exact q11EdgeS003G004082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P01LogArgument = N3.frac (1623102964309601969314729502870738363483089) (397825154883257628213409735292290506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397825154883257628213409735292290506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397825154883257628213409735292290506249999 rfl
  have hInt7 : (0 : Int) * 397825154883257628213409735292290506250000 < (1623102964309601969314729502870738363483089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1623102964309601969314729502870738363483088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P01LogPositive.lo = N3.frac (773001977951) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G004082P01LogPositive.hi = N3.frac (24156311811) (17179869184) := rfl
  have hBridge11 : q11EdgeS003G004082P01LogValue.lo = N3.frac (773001977951) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G004082P01LogValue.hi = N3.frac (24156311811) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (773001977951 : Int) * 549755813888 = (773001977951 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G004082P01LogPositive.lo = q11EdgeS003G004082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24156311811 : Int) * 17179869184 = (24156311811 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS003G004082P01LogPositive.hi = q11EdgeS003G004082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P01AtanMagnitude : Rat := ((1266613596407263945783 : Rat) / 137087423587500000000)
def q11EdgeS003G004082P01AtanReduced : Rat := ((137087423587500000000 : Rat) / 1266613596407263945783)
def q11EdgeS003G004082P01AtanRatio : Rat := ((137087423587500000000 : Rat) / 1266613596407263945783)
def q11EdgeS003G004082P01AtanDown : Rat := ((119001735559 : Rat) / 1099511627776)
def q11EdgeS003G004082P01AtanUp : Rat := ((14875216945 : Rat) / 137438953472)
def q11EdgeS003G004082P01AtanIndex : Nat := 0
theorem q11EdgeS003G004082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P01AtanArgument = q11EdgeS003G004082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P01AtanArgument = N3.frac (1266613596407263945783) (137087423587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt5 : (0 : Int) * 137087423587500000000 ≤ (1266613596407263945783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266613596407263945783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P01AtanMagnitude = N3.frac (1266613596407263945783) (137087423587500000000) := rfl
  have hInt8 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266613596407263945783 : Int) * 137087423587500000000 = (1266613596407263945783 : Int) * 137087423587500000000 := rfl
  have hBridge11 : q11EdgeS003G004082P01AtanArgument = q11EdgeS003G004082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P01AtanMagnitude = q11EdgeS003G004082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P01AtanMagnitude = N3.frac (1266613596407263945783) (137087423587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt5 : (1 : Int) * 137087423587500000000 < (1266613596407263945783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129526172819763945782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137087423587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137087423587500000000 * (1266613596407263945783 : Int) = (137087423587500000000 : Int) * 1 * (1266613596407263945783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P01AtanMagnitude) = N3.frac (137087423587500000000) (1266613596407263945783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P01AtanReduced = N3.frac (137087423587500000000) (1266613596407263945783) := rfl
  have hInt14 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137087423587500000000 : Int) * 1266613596407263945783 = (137087423587500000000 : Int) * 1266613596407263945783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P01AtanMagnitude) = q11EdgeS003G004082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P01AtanIndex_exact : atIdx q11EdgeS003G004082P01AtanReduced = q11EdgeS003G004082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P01AtanReduced = N3.frac (137087423587500000000) (1266613596407263945783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1266613596407263945783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266613596407263945782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (137087423587500000000 : Int) * 8 < (1 : Int) * 1266613596407263945783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169914207707263945782 rfl
  have hBridge13 : q11EdgeS003G004082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082P01AtanIndex]
theorem q11EdgeS003G004082P01AtanRatio_exact : (q11EdgeS003G004082P01AtanReduced - (q11EdgeS003G004082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P01AtanReduced * ((q11EdgeS003G004082P01AtanIndex : Rat) / 4)) = q11EdgeS003G004082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P01AtanReduced = N3.frac (137087423587500000000) (1266613596407263945783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137087423587500000000 : Int) * 1 - (0 : Int) * 1266613596407263945783) * (1266613596407263945783 : Int) = (137087423587500000000 : Int) * 1266613596407263945783 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082P01AtanReduced - ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (137087423587500000000) (1266613596407263945783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137087423587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1266613596407263945783 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082P01AtanReduced * ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P01AtanReduced * ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137087423587500000000 : Int) * 1 * (1266613596407263945783 : Int) = (137087423587500000000 : Int) * 1266613596407263945783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P01AtanReduced - ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P01AtanReduced * ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (137087423587500000000) (1266613596407263945783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P01AtanRatio = N3.frac (137087423587500000000) (1266613596407263945783) := rfl
  have hInt35 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1266613596407263945783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (137087423587500000000 : Int) * 1266613596407263945783 = (137087423587500000000 : Int) * 1266613596407263945783 := rfl
  have hBridge38 : ((q11EdgeS003G004082P01AtanReduced - ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P01AtanReduced * ((q11EdgeS003G004082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P01AtanDown_exact : rdn q11EdgeS003G004082P01AtanRatio = q11EdgeS003G004082P01AtanDown := by
  have hBridge1 : q11EdgeS003G004082P01AtanRatio = N3.frac (137087423587500000000) (1266613596407263945783) := rfl
  have hInt2 : 0 < (1266613596407263945783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119001735559 : Int) * 1266613596407263945783 ≤ (137087423587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218966023616520802303 rfl
  have hInt4 : (137087423587500000000 : Int) * 1099511627776 < ((119001735559 : Int)+1) * 1266613596407263945783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47647572790743143479 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P01AtanRatio) = N3.frac (119001735559) 1099511627776 := root129_rdn_cert (119001735559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119001735559 : Int) * 1099511627776 = (119001735559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P01AtanRatio) = q11EdgeS003G004082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P01AtanUp_exact : rup q11EdgeS003G004082P01AtanRatio = q11EdgeS003G004082P01AtanUp := by
  have hBridge1 : q11EdgeS003G004082P01AtanRatio = N3.frac (137087423587500000000) (1266613596407263945783) := rfl
  have hInt2 : 0 < (1266613596407263945783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119001735560 : Int)-1) * 1266613596407263945783 < (137087423587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218966023616520802302 rfl
  have hInt4 : (137087423587500000000 : Int) * 1099511627776 ≤ (119001735560 : Int) * 1266613596407263945783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47647572790743143480 rfl
  have hBridge5 : (rup q11EdgeS003G004082P01AtanRatio) = N3.frac (119001735560) 1099511627776 := root129_rup_cert (119001735560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P01AtanUp = N3.frac (14875216945) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119001735560 : Int) * 137438953472 = (14875216945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P01AtanRatio) = q11EdgeS003G004082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P01AtanH0 : Rat := ((1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G004082P01AtanH1 : Rat := ((349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G004082P01AtanH2 : Rat := ((173467497568351515313705200702226590744951774958128621876789785273910330499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G004082P01AtanH3 : Rat := ((143383048931691990243462348387411600915437557957855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082P01AtanH4 : Rat := ((13170731298166433436385607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P01AtanP1 : Rat := ((14161413066054165042481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082P01AtanP2 : Rat := ((200545620027409627436624690765318968534635361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082P01AtanP3 : Rat := ((2840009363796092538143372109596690740174585065143220452648409770641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082P01AtanP4 : Rat := ((40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082P01AtanP5 : Rat := ((569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082P01AtanP6 : Rat := ((8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082P01AtanH6_exact : hsum (-q11EdgeS003G004082P01AtanDown ^ 2) 6 0 = q11EdgeS003G004082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge8 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (-14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P01AtanH5_exact : hsum (-q11EdgeS003G004082P01AtanDown ^ 2) 5 1 = q11EdgeS003G004082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge8 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (-14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14161413066054165042481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH6)) = q11EdgeS003G004082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P01AtanDown ^ 2) 5 0 q11EdgeS003G004082P01AtanH6 q11EdgeS003G004082P01AtanH5 q11EdgeS003G004082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15f0b9775951d522 : q11EdgeS003G004082P01AtanH4 = N3.frac (13170731298166433436385607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanH4_exact : hsum (-q11EdgeS003G004082P01AtanDown ^ 2) 4 2 = q11EdgeS003G004082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge8 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (-14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P01AtanH4 = N3.frac (13170731298166433436385607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15f0b9775951d522
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14161413066054165042481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14161413066054165042481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH5) = N3.frac (-14161413066054165042481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14161413066054165042481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13170731298166433436385607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH5)) = N3.frac (13170731298166433436385607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13170731298166433436385607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13170731298166433436385607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH5)) = q11EdgeS003G004082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P01AtanDown ^ 2) 4 1 q11EdgeS003G004082P01AtanH5 q11EdgeS003G004082P01AtanH4 q11EdgeS003G004082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2926987cc1ec9a9 : q11EdgeS003G004082P01AtanH3 = N3.frac (143383048931691990243462348387411600915437557957855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanH3_exact : hsum (-q11EdgeS003G004082P01AtanDown ^ 2) 3 3 = q11EdgeS003G004082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge8 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (-14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P01AtanH3 = N3.frac (143383048931691990243462348387411600915437557957855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2926987cc1ec9a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P01AtanH4 = N3.frac (13170731298166433436385607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15f0b9775951d522
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14161413066054165042481 : Int) * (13170731298166433436385607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-186516166295342665528921435928631147214251970967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH4) = N3.frac (-186516166295342665528921435928631147214251970967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-186516166295342665528921435928631147214251970967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143383048931691990243462348387411600915437557957855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH4)) = N3.frac (143383048931691990243462348387411600915437557957855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143383048931691990243462348387411600915437557957855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143383048931691990243462348387411600915437557957855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH4)) = q11EdgeS003G004082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P01AtanDown ^ 2) 3 2 q11EdgeS003G004082P01AtanH4 q11EdgeS003G004082P01AtanH3 q11EdgeS003G004082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_561cb20f24014814 : q11EdgeS003G004082P01AtanH2 = N3.frac (173467497568351515313705200702226590744951774958128621876789785273910330499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanH2_exact : hsum (-q11EdgeS003G004082P01AtanDown ^ 2) 2 4 = q11EdgeS003G004082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge8 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (-14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P01AtanH2 = N3.frac (173467497568351515313705200702226590744951774958128621876789785273910330499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_561cb20f24014814
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P01AtanH3 = N3.frac (143383048931691990243462348387411600915437557957855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2926987cc1ec9a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14161413066054165042481 : Int) * (143383048931691990243462348387411600915437557957855 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-290072368941706663008250374264468464393826166511530995449845730811805465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH3) = N3.frac (-290072368941706663008250374264468464393826166511530995449845730811805465) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-290072368941706663008250374264468464393826166511530995449845730811805465 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173467497568351515313705200702226590744951774958128621876789785273910330499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH3)) = N3.frac (173467497568351515313705200702226590744951774958128621876789785273910330499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173467497568351515313705200702226590744951774958128621876789785273910330499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173467497568351515313705200702226590744951774958128621876789785273910330499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH3)) = q11EdgeS003G004082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P01AtanDown ^ 2) 2 3 q11EdgeS003G004082P01AtanH3 q11EdgeS003G004082P01AtanH2 q11EdgeS003G004082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_35f965ea66029478 : q11EdgeS003G004082P01AtanH1 = N3.frac (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanH1_exact : hsum (-q11EdgeS003G004082P01AtanDown ^ 2) 1 5 = q11EdgeS003G004082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge8 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (-14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P01AtanH1 = N3.frac (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35f965ea66029478
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P01AtanH2 = N3.frac (173467497568351515313705200702226590744951774958128621876789785273910330499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_561cb20f24014814
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-14161413066054165042481 : Int) * (173467497568351515313705200702226590744951774958128621876789785273910330499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2456544886600172251419266442124771581705741473750922383081447696113506447908185121206463084928019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH2) = N3.frac (-2456544886600172251419266442124771581705741473750922383081447696113506447908185121206463084928019) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2456544886600172251419266442124771581705741473750922383081447696113506447908185121206463084928019 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH2)) = N3.frac (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH2)) = q11EdgeS003G004082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P01AtanDown ^ 2) 1 4 q11EdgeS003G004082P01AtanH2 q11EdgeS003G004082P01AtanH1 q11EdgeS003G004082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1aa6f1da3ec8f0f7 : q11EdgeS003G004082P01AtanH0 = N3.frac (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanH0_exact : hsum (-q11EdgeS003G004082P01AtanDown ^ 2) 0 6 = q11EdgeS003G004082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge8 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (-14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P01AtanH0 = N3.frac (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1aa6f1da3ec8f0f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P01AtanH1 = N3.frac (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35f965ea66029478
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-14161413066054165042481 : Int) * (349981316040349991343759315075851327327740504715096784658180417594552748305897505632582281259607021 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4956229981848644503479381906065614473467830198611753514360582107651872431668517570568243552325306561256890890481830859101 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH1) = N3.frac (-4956229981848644503479381906065614473467830198611753514360582107651872431668517570568243552325306561256890890481830859101) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4956229981848644503479381906065614473467830198611753514360582107651872431668517570568243552325306561256890890481830859101 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH1)) = N3.frac (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P01AtanDown ^ 2)) * q11EdgeS003G004082P01AtanH1)) = q11EdgeS003G004082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P01AtanDown ^ 2) 0 5 q11EdgeS003G004082P01AtanH1 q11EdgeS003G004082P01AtanH0 q11EdgeS003G004082P01AtanH1_exact hBridge33
theorem q11EdgeS003G004082P01AtanP0_exact : (q11EdgeS003G004082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4730c05934570b40 : q11EdgeS003G004082P01AtanP1 = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanP1_exact : (q11EdgeS003G004082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P01AtanP1 = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4730c05934570b40
  have hBridge2 : q11EdgeS003G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge10 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14161413066054165042481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01AtanP0 * (q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14161413066054165042481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14161413066054165042481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P01AtanP0 * (q11EdgeS003G004082P01AtanDown ^ 2)) = q11EdgeS003G004082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01AtanDown ^ 2) 0 q11EdgeS003G004082P01AtanP0 q11EdgeS003G004082P01AtanP1 q11EdgeS003G004082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53f6bb77feab6d5a : q11EdgeS003G004082P01AtanP2 = N3.frac (200545620027409627436624690765318968534635361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanP2_exact : (q11EdgeS003G004082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P01AtanP2 = N3.frac (200545620027409627436624690765318968534635361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53f6bb77feab6d5a
  have hBridge2 : q11EdgeS003G004082P01AtanP1 = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4730c05934570b40
  have hBridge3 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge10 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14161413066054165042481 : Int) * (14161413066054165042481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (200545620027409627436624690765318968534635361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01AtanP1 * (q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (200545620027409627436624690765318968534635361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200545620027409627436624690765318968534635361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (200545620027409627436624690765318968534635361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P01AtanP1 * (q11EdgeS003G004082P01AtanDown ^ 2)) = q11EdgeS003G004082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01AtanDown ^ 2) 1 q11EdgeS003G004082P01AtanP1 q11EdgeS003G004082P01AtanP2 q11EdgeS003G004082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e13c34905c74711d : q11EdgeS003G004082P01AtanP3 = N3.frac (2840009363796092538143372109596690740174585065143220452648409770641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanP3_exact : (q11EdgeS003G004082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P01AtanP3 = N3.frac (2840009363796092538143372109596690740174585065143220452648409770641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e13c34905c74711d
  have hBridge2 : q11EdgeS003G004082P01AtanP2 = N3.frac (200545620027409627436624690765318968534635361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53f6bb77feab6d5a
  have hBridge3 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge10 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200545620027409627436624690765318968534635361 : Int) * (14161413066054165042481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2840009363796092538143372109596690740174585065143220452648409770641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01AtanP2 * (q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (2840009363796092538143372109596690740174585065143220452648409770641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2840009363796092538143372109596690740174585065143220452648409770641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2840009363796092538143372109596690740174585065143220452648409770641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P01AtanP2 * (q11EdgeS003G004082P01AtanDown ^ 2)) = q11EdgeS003G004082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01AtanDown ^ 2) 2 q11EdgeS003G004082P01AtanP2 q11EdgeS003G004082P01AtanP3 q11EdgeS003G004082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_12afa457c4b705a6 : q11EdgeS003G004082P01AtanP4 = N3.frac (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanP4_exact : (q11EdgeS003G004082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P01AtanP4 = N3.frac (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12afa457c4b705a6
  have hBridge2 : q11EdgeS003G004082P01AtanP3 = N3.frac (2840009363796092538143372109596690740174585065143220452648409770641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e13c34905c74711d
  have hBridge3 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge10 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2840009363796092538143372109596690740174585065143220452648409770641 : Int) * (14161413066054165042481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01AtanP3 * (q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P01AtanP3 * (q11EdgeS003G004082P01AtanDown ^ 2)) = q11EdgeS003G004082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01AtanDown ^ 2) 3 q11EdgeS003G004082P01AtanP3 q11EdgeS003G004082P01AtanP4 q11EdgeS003G004082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e038e5592dcb087 : q11EdgeS003G004082P01AtanP5 = N3.frac (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanP5_exact : (q11EdgeS003G004082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P01AtanP5 = N3.frac (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e038e5592dcb087
  have hBridge2 : q11EdgeS003G004082P01AtanP4 = N3.frac (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12afa457c4b705a6
  have hBridge3 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge10 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40218545712178161457245106309892903101454475404366239012863655118244369759489865231600321 : Int) * (14161413066054165042481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01AtanP4 * (q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P01AtanP4 * (q11EdgeS003G004082P01AtanDown ^ 2)) = q11EdgeS003G004082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01AtanDown ^ 2) 4 q11EdgeS003G004082P01AtanP4 q11EdgeS003G004082P01AtanP5 q11EdgeS003G004082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c93fdd5dd49da11 : q11EdgeS003G004082P01AtanP6 = N3.frac (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanP6_exact : (q11EdgeS003G004082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P01AtanP6 = N3.frac (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c93fdd5dd49da11
  have hBridge2 : q11EdgeS003G004082P01AtanP5 = N3.frac (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e038e5592dcb087
  have hBridge3 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119001735559 : Int) * (119001735559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14161413066054165042481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P01AtanDown ^ 2) = (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanDown) := pow_two q11EdgeS003G004082P01AtanDown
  have hBridge10 : (q11EdgeS003G004082P01AtanDown ^ 2) = N3.frac (14161413066054165042481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (569551438746136530217512619375848561090114041842618388919211374657037552277915694351525742202352782290578236401 : Int) * (14161413066054165042481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P01AtanP5 * (q11EdgeS003G004082P01AtanDown ^ 2)) = N3.frac (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P01AtanP5 * (q11EdgeS003G004082P01AtanDown ^ 2)) = q11EdgeS003G004082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P01AtanDown ^ 2) 5 q11EdgeS003G004082P01AtanP5 q11EdgeS003G004082P01AtanP6 q11EdgeS003G004082P01AtanP5_exact hBridge19
def q11EdgeS003G004082P01AtanSeries : QI := ⟨((2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Rat) / (6435 * 2 ^ 520)), ((2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G004082P01AtanShifted : QI := ⟨((2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Rat) / (6435 * 2 ^ 520)), ((2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G004082P01AtanPositive : QI := ⟨((616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651 : Rat) / (122737884521484375 * 2 ^ 520)), ((616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G004082P01AtanValue : QI := ⟨((1608568515789 : Rat) / 1099511627776), ((1608568515791 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6964c0dd23d5abcc : q11EdgeS003G004082P01AtanSeries.lo = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0f84caeba1cb7d7 : q11EdgeS003G004082P01AtanSeries.hi = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanSeries_exact : atser q11EdgeS003G004082P01AtanRatio = q11EdgeS003G004082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P01AtanRatio q11EdgeS003G004082P01AtanDown q11EdgeS003G004082P01AtanUp q11EdgeS003G004082P01AtanH0 q11EdgeS003G004082P01AtanP6 q11EdgeS003G004082P01AtanSeries
    q11EdgeS003G004082P01AtanDown_exact q11EdgeS003G004082P01AtanUp_exact q11EdgeS003G004082P01AtanH0_exact q11EdgeS003G004082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P01AtanDown = N3.frac (119001735559) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P01AtanUp = N3.frac (14875216945) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G004082P01AtanH0 = N3.frac (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1aa6f1da3ec8f0f7
  have hBridge7 : q11EdgeS003G004082P01AtanP6 = N3.frac (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c93fdd5dd49da11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119001735559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119001735559 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (119001735559 : Int) * (1273257459671171107376200608235425263319736537251853885336815799379968700466667873771106206321342919999515179236028178362019 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (151519847514312811215823819111367034801483229871595468645358461404908231454631290208389972859556144343539197767652312926909470807333621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanH0) = N3.frac (151519847514312811215823819111367034801483229871595468645358461404908231454631290208389972859556144343539197767652312926909470807333621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119001735559 : Int) * (8065653186449486293916986184582884089057486616596995519237929616036073725466450223060904604562433310644803538615275930126714225550881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (959826727604467490060104140235988735083567627897457281254259997370179251282586473371130333303464153738925810479802511274757007630569421861477479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanP6) = N3.frac (959826727604467490060104140235988735083567627897457281254259997370179251282586473371130333303464153738925810479802511274757007630569421861477479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (959826727604467490060104140235988735083567627897457281254259997370179251282586473371130333303464153738925810479802511274757007630569421861477479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (959826727604467490060104140235988735083567627897457281254259997370179251282586473371130333303464153738925810479802511274757007630569421861477479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanP6) / (13 : Rat)) = N3.frac (959826727604467490060104140235988735083567627897457281254259997370179251282586473371130333303464153738925810479802511274757007630569421861477479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((151519847514312811215823819111367034801483229871595468645358461404908231454631290208389972859556144343539197767652312926909470807333621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (959826727604467490060104140235988735083567627897457281254259997370179251282586473371130333303464153738925810479802511274757007630569421861477479 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanH0) - ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanP6) / (13 : Rat))) = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((151519847514312811215823819111367034801483229871595468645358461404908231454631290208389972859556144343539197767652312926909470807333621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (959826727604467490060104140235988735083567627897457281254259997370179251282586473371130333303464153738925810479802511274757007630569421861477479 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2381291325974090342788093073288576148150393790202053027314373535701596157536495933801876959446020996091692971235641800667968630963973953307668306832304286214953 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanH0) + ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanP6) / (13 : Rat))) = N3.frac (2381291325974090342788093073288576148150393790202053027314373535701596157536495933801876959446020996091692971235641800667968630963973953307668306832304286214953) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14875216945 : Int) * 1099511627776 - (119001735559 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G004082P01AtanUp - q11EdgeS003G004082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2381291325974090342788093073288576148150393790202053027314373535701596157536495933801876959446020996091692971235641800667968630963973953307668306832304286214953 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanH0) + ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P01AtanUp - q11EdgeS003G004082P01AtanDown)) = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082P01AtanSeries.lo = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6964c0dd23d5abcc
  have hBridge52 : q11EdgeS003G004082P01AtanSeries.hi = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0f84caeba1cb7d7
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanH0) - ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanP6) / (13 : Rat))) = q11EdgeS003G004082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanH0) + ((q11EdgeS003G004082P01AtanDown * q11EdgeS003G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P01AtanUp - q11EdgeS003G004082P01AtanDown)) = q11EdgeS003G004082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cb2248cd6454bd43 : q11EdgeS003G004082P01AtanShifted.lo = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ede8b0d99679573 : q11EdgeS003G004082P01AtanShifted.hi = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanShifted_exact : atanS q11EdgeS003G004082P01AtanReduced = q11EdgeS003G004082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P01AtanReduced q11EdgeS003G004082P01AtanRatio q11EdgeS003G004082P01AtanIndex q11EdgeS003G004082P01AtanSeries q11EdgeS003G004082P01AtanShifted
    q11EdgeS003G004082P01AtanIndex_exact q11EdgeS003G004082P01AtanRatio_exact q11EdgeS003G004082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P01AtanSeries.lo = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6964c0dd23d5abcc
  have hBridge5 : q11EdgeS003G004082P01AtanSeries.hi = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0f84caeba1cb7d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082P01AtanSeries.lo) = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082P01AtanSeries.hi) = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082P01AtanShifted.lo = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb2248cd6454bd43
  have hBridge17 : q11EdgeS003G004082P01AtanShifted.hi = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ede8b0d99679573
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082P01AtanSeries.lo) = q11EdgeS003G004082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082P01AtanSeries.hi) = q11EdgeS003G004082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_11639ae66ec7325c : q11EdgeS003G004082P01AtanPositive.lo = N3.frac (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a605ca3219429a3d : q11EdgeS003G004082P01AtanPositive.hi = N3.frac (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P01AtanPositive_exact : atanP q11EdgeS003G004082P01AtanMagnitude = q11EdgeS003G004082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P01AtanMagnitude q11EdgeS003G004082P01AtanReduced q11EdgeS003G004082P01AtanShifted q11EdgeS003G004082P01AtanPositive
    q11EdgeS003G004082P01AtanReduced_exact q11EdgeS003G004082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P01AtanMagnitude = N3.frac (1266613596407263945783) (137087423587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt7 : (1 : Int) * 137087423587500000000 < (1266613596407263945783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129526172819763945782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P01AtanShifted.lo = N3.frac (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb2248cd6454bd43
  have hBridge24 : q11EdgeS003G004082P01AtanShifted.hi = N3.frac (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ede8b0d99679573
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2381291325994178794709376483297516726324112815379545256362422625057374832571685200941182151211495165864906542070055286969734882582306161031164526948250263497513 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P01AtanShifted.hi) = N3.frac (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2381291325973140114327764650473416645051560161354320295362755052993154440139099456343107198837383577061722541723440264115593626477811943870114043104661423510743 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P01AtanShifted.lo) = N3.frac (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P01AtanPositive.lo = N3.frac (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11639ae66ec7325c
  have hBridge46 : q11EdgeS003G004082P01AtanPositive.hi = N3.frac (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a605ca3219429a3d
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P01AtanShifted.hi) = q11EdgeS003G004082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P01AtanShifted.lo) = q11EdgeS003G004082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P01AtanValue_exact : atanI q11EdgeS003G004082P01AtanArgument = q11EdgeS003G004082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P01AtanArgument q11EdgeS003G004082P01AtanMagnitude q11EdgeS003G004082P01AtanPositive q11EdgeS003G004082P01AtanValue
    q11EdgeS003G004082P01AtanMagnitude_exact q11EdgeS003G004082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P01AtanArgument = N3.frac (1266613596407263945783) (137087423587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137087423587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137087423587499999999 rfl
  have hInt7 : (0 : Int) * 137087423587500000000 ≤ (1266613596407263945783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266613596407263945783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P01AtanPositive.lo = N3.frac (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11639ae66ec7325c
  have hBridge10 : q11EdgeS003G004082P01AtanPositive.hi = N3.frac (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a605ca3219429a3d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1608568515789 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119557553076998770726624108124643099326933029796951718129784997696744183661920397608637121709177156393635519116121101478159921988509220429364864042978304868587535535676850176 rfl
  have hInt13 : (616333986120667290620715877359235663930248750183536042973928271795896906778231977174674281648017623448155513764748875902597865840974255397027807942594063873888826184764718651 : Int) * 1099511627776 < ((1608568515789 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 301727818159234687944073405857068911563348801528790720276714601377228235935361217604839739173166708631683597131095879660726338928946229656598517457774386331412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P01AtanPositive.lo) = N3.frac (1608568515789) 1099511627776 := root129_rdn_cert (1608568515789 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1608568515791 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139485290553386317794035428422759747136480433521077837121351325650861327398633594137570883284824763523643300215763840353932782957794828644270177581473987683696921888300204031 rfl
  have hInt17 : (616333986121068571605442769166438027231760972151813914570884326720962439809814221580377299423305659423453549931240502127255659086556924950111660402034949064740128993147388357 : Int) * 1099511627776 ≤ (1608568515791 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 281800080682847140876662085558952263753801397804664601285148273423111092198648021075905977597519101501675816031453140784953477959660621441693203919278703516303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G004082P01AtanPositive.hi) = N3.frac (1608568515791) 1099511627776 := root129_rup_cert (1608568515791 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P01AtanValue.lo = N3.frac (1608568515789) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082P01AtanValue.hi = N3.frac (1608568515791) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608568515789 : Int) * 1099511627776 = (1608568515789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P01AtanPositive.lo) = q11EdgeS003G004082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608568515791 : Int) * 1099511627776 = (1608568515791 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P01AtanPositive.hi) = q11EdgeS003G004082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P01 : EV := ⟨⟨((-153033689837 : Rat) / 549755813888), ((-153033689835 : Rat) / 549755813888)⟩, ⟨((773001977951 : Rat) / 1099511627776), ((24156311811 : Rat) / 34359738368)⟩, ⟨((1608568515789 : Rat) / 1099511627776), ((1608568515791 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082P01AtU_exact : edge q11EdgeS003G004082P01U q11EdgeS003G004082Y = q11EdgeS003G004082P01 := by
  refine q11Edge082_exact q11EdgeS003G004082P01U q11EdgeS003G004082Y q11EdgeS003G004082P01LogArgument q11EdgeS003G004082P01AtanArgument q11EdgeS003G004082P01LogValue q11EdgeS003G004082P01AtanValue q11EdgeS003G004082P01
    q11EdgeS003G004082P01LogArgument_exact q11EdgeS003G004082P01AtanArgument_exact q11EdgeS003G004082P01LogValue_exact q11EdgeS003G004082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P01U = N3.frac (1266613596407263945783) (630733822529962022500) := rfl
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
  have hInt18 : (0 : Int) * 630733822529962022500 ≤ (1266613596407263945783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266613596407263945783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P01LogValue.lo = N3.frac (773001977951) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G004082P01LogValue.hi = N3.frac (24156311811) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (773001977951 : Int) * (1099511627776 : Int) = (773001977951 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.lo) = N3.frac (773001977951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (24156311811 : Int) * (34359738368 : Int) = (24156311811 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.hi) = N3.frac (24156311811) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P01AtanValue.lo = N3.frac (1608568515789) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082P01AtanValue.hi = N3.frac (1608568515791) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((773001977951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-326509649825 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.lo) - (1 : Rat)) = N3.frac (-326509649825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27739966876131889835617445478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1266613596407263945783 : Int) * (-326509649825 : Int) * (27739966876131889835617445478400 : Int) = (-16542462473060785160958204617519 : Int) * 630733822529962022500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.lo) - (1 : Rat))) = N3.frac (-16542462473060785160958204617519) (27739966876131889835617445478400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1608568515789 : Int) * (4334369824395607786815225856 : Int) = (1378215709334267654831484375 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.lo) = N3.frac (1378215709334267654831484375) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27739966876131889835617445478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27739966876131889835617445478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16542462473060785160958204617519 : Int) * 4334369824395607786815225856 + (1378215709334267654831484375 : Int) * 27739966876131889835617445478400) * (27739966876131889835617445478400 : Int) = (-7721881933321472170036704617519 : Int) * 27739966876131889835617445478400 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.lo)) = N3.frac (-7721881933321472170036704617519) (27739966876131889835617445478400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((24156311811 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10203426557 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.hi) - (1 : Rat)) = N3.frac (-10203426557) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630733822529962022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21671849121978038934076129280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1266613596407263945783 : Int) * (-10203426557 : Int) * (21671849121978038934076129280000 : Int) = (-12923798807039156732110870359131 : Int) * 630733822529962022500 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.hi) - (1 : Rat))) = N3.frac (-12923798807039156732110870359131) (21671849121978038934076129280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1608568515791 : Int) * (4334369824395607786815225856 : Int) = (1378215709335981247626328125 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.hi) = N3.frac (1378215709335981247626328125) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21671849121978038934076129280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21671849121978038934076129280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12923798807039156732110870359131 : Int) * 4334369824395607786815225856 + (1378215709335981247626328125 : Int) * 21671849121978038934076129280000) * (21671849121978038934076129280000 : Int) = (-6032720260359250493979229734131 : Int) * 21671849121978038934076129280000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.hi)) = N3.frac (-6032720260359250493979229734131) (21671849121978038934076129280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27739966876131889835617445478400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-306067379674 : Int) * 27739966876131889835617445478400 ≤ (-7721881933321472170036704617519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20865094847325985780236189433856 rfl
  have hInt80 : (-7721881933321472170036704617519 : Int) * 1099511627776 < ((-306067379674 : Int)+1) * 27739966876131889835617445478400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6874872028805904055381256044543 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.lo))) = N3.frac (-306067379674) 1099511627776 := root129_rdn_cert (-306067379674 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21671849121978038934076129280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-306067379670 : Int)-1) * 21671849121978038934076129280000 < (-6032720260359250493979229734131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4226395785463827450804352057343 rfl
  have hInt84 : (-6032720260359250493979229734131 : Int) * 1099511627776 ≤ (-306067379670 : Int) * 21671849121978038934076129280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17445453336514211483271777222656 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.hi))) = N3.frac (-306067379670) 1099511627776 := root129_rup_cert (-306067379670 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P01.g.lo = N3.frac (-153033689837) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-306067379674 : Int) * 549755813888 = (-153033689837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.lo))) = q11EdgeS003G004082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P01.g.hi = N3.frac (-153033689835) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-306067379670 : Int) * 549755813888 = (-153033689835 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P01AtanValue.hi))) = q11EdgeS003G004082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P01.l.lo = N3.frac (773001977951) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (773001977951 : Int) * 1099511627776 = (773001977951 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.lo) = q11EdgeS003G004082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P01.l.hi = N3.frac (24156311811) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (24156311811 : Int) * 34359738368 = (24156311811 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P01LogValue.hi) = q11EdgeS003G004082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P01.a.lo = N3.frac (1608568515789) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1608568515789 : Int) * 1099511627776 = (1608568515789 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082P01AtanValue.lo = q11EdgeS003G004082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P01.a.hi = N3.frac (1608568515791) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1608568515791 : Int) * 1099511627776 = (1608568515791 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082P01AtanValue.hi = q11EdgeS003G004082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P01_exact : edge (q11EdgeS003G004082X - pinnedEdge 1) q11EdgeS003G004082Y = q11EdgeS003G004082P01 := by
  rw [q11EdgeS003G004082P01U_exact]
  exact q11EdgeS003G004082P01AtU_exact

end Li2Lean.P0.Q11Data
end
