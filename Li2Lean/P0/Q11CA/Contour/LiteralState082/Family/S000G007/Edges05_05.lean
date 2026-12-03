/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082P05U : Rat := ((3828415187375616877397 : Rat) / 2500082727881762702500)
def q11EdgeS000G007082P05LogArgument : Rat := ((14657847430140159155432096695063472929495609 : Rat) / 6250413646252715933443684898520103506250000)
def q11EdgeS000G007082P05AtanArgument : Rat := ((3828415187375616877397 : Rat) / 32933010975000000000)
theorem q11EdgeS000G007082P05U_exact : q11EdgeS000G007082X - pinnedEdge 5 = q11EdgeS000G007082P05U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (28 : Int) * 5000165455763525405000) * (2500082727881762702500 : Int) = (3828415187375616877397 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 5) = N3.frac (3828415187375616877397) (2500082727881762702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P05U = N3.frac (3828415187375616877397) (2500082727881762702500) := rfl
  have hInt9 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828415187375616877397 : Int) * 2500082727881762702500 = (3828415187375616877397 : Int) * 2500082727881762702500 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 5) = q11EdgeS000G007082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P05LogArgument_exact : q11EdgeS000G007082P05U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P05LogArgument := by
  have hBridge1 : q11EdgeS000G007082P05U = N3.frac (3828415187375616877397) (2500082727881762702500) := rfl
  have hInt2 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828415187375616877397 : Int) * (3828415187375616877397 : Int) * (6250413646252715933443684898520103506250000 : Int) = (14656762846928279684981471695063472929495609 : Int) * 2500082727881762702500 * 2500082727881762702500 := rfl
  have hBridge6 : (q11EdgeS000G007082P05U * q11EdgeS000G007082P05U) = N3.frac (14656762846928279684981471695063472929495609) (6250413646252715933443684898520103506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05U ^ 2) = (q11EdgeS000G007082P05U * q11EdgeS000G007082P05U) := pow_two q11EdgeS000G007082P05U
  have hBridge8 : (q11EdgeS000G007082P05U ^ 2) = N3.frac (14656762846928279684981471695063472929495609) (6250413646252715933443684898520103506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14656762846928279684981471695063472929495609 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 6250413646252715933443684898520103506250000) * (6250413646252715933443684898520103506250000 : Int) = (14657847430140159155432096695063472929495609 : Int) * 6250413646252715933443684898520103506250000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P05U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (14657847430140159155432096695063472929495609) (6250413646252715933443684898520103506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P05LogArgument = N3.frac (14657847430140159155432096695063472929495609) (6250413646252715933443684898520103506250000) := rfl
  have hInt23 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14657847430140159155432096695063472929495609 : Int) * 6250413646252715933443684898520103506250000 = (14657847430140159155432096695063472929495609 : Int) * 6250413646252715933443684898520103506250000 := rfl
  have hBridge26 : ((q11EdgeS000G007082P05U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P05AtanArgument_exact : q11EdgeS000G007082P05U / q11EdgeS000G007082Y = q11EdgeS000G007082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P05U = N3.frac (3828415187375616877397) (2500082727881762702500) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828415187375616877397 : Int) * 1000033091152705081 * (32933010975000000000 : Int) = (3828415187375616877397 : Int) * 2500082727881762702500 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P05U / q11EdgeS000G007082Y) = N3.frac (3828415187375616877397) (32933010975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P05AtanArgument = N3.frac (3828415187375616877397) (32933010975000000000) := rfl
  have hInt10 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828415187375616877397 : Int) * 32933010975000000000 = (3828415187375616877397 : Int) * 32933010975000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P05U / q11EdgeS000G007082Y) = q11EdgeS000G007082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P05LogK : Int := 1
def q11EdgeS000G007082P05LogDown : Rat := ((1289232569213 : Rat) / 1099511627776)
def q11EdgeS000G007082P05LogUp : Rat := ((644616284607 : Rat) / 549755813888)
def q11EdgeS000G007082P05LogY : Rat := ((189720941437 : Rat) / 2388744196989)
theorem q11EdgeS000G007082P05LogK_exact : logRed q11EdgeS000G007082P05LogArgument = q11EdgeS000G007082P05LogK := by
  have hBridge1 : q11EdgeS000G007082P05LogArgument = N3.frac (14657847430140159155432096695063472929495609) (6250413646252715933443684898520103506250000) := rfl
  have hInt2 : (6250413646252715933443684898520103506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1559313686489190594428459111778389507491289 : Int) * 14657847430140159155432096695063472929495609 + (-3656747122007009950837081934030094025050277 : Int) * 6250413646252715933443684898520103506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P05LogArgument.num = (14657847430140159155432096695063472929495609 : Int) ∧ q11EdgeS000G007082P05LogArgument.den = (6250413646252715933443684898520103506250000 : Nat) := N3.canonical hInt2 (1559313686489190594428459111778389507491289) (-3656747122007009950837081934030094025050277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14657847430140159155432096695063472929495609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14657847430140159155432096695063472929495609 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14657847430140159155432096695063472929495609 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250413646252715933443684898520103506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250413646252715933443684898520103506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250413646252715933443684898520103506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12500827292505431866887369797040207012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14657847430140159155432096695063472929495609 : Int) * 1 * (12500827292505431866887369797040207012500000 : Int) = (14657847430140159155432096695063472929495609 : Int) * 6250413646252715933443684898520103506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P05LogArgument / pow2z (1 : Int)) = N3.frac (14657847430140159155432096695063472929495609) (12500827292505431866887369797040207012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12500827292505431866887369797040207012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500827292505431866887369797040207012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14657847430140159155432096695063472929495609 : Int) * 3 ≤ (4 : Int) * 12500827292505431866887369797040207012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6029766879601250001253189102970409261513173 rfl
  have hBridge42 : (q11EdgeS000G007082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12500827292505431866887369797040207012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500827292505431866887369797040207012499999 rfl
  have hInt45 : (2 : Int) * 12500827292505431866887369797040207012500000 ≤ (14657847430140159155432096695063472929495609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18971887705409613732521550491110004763486827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14657847430140159155432096695063472929495609 : Int) - (Nat.log2 6250413646252715933443684898520103506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G007082P05LogDown_exact : rdn (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK) = q11EdgeS000G007082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogArgument = N3.frac (14657847430140159155432096695063472929495609) (6250413646252715933443684898520103506250000) := rfl
  have hInt10 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500827292505431866887369797040207012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657847430140159155432096695063472929495609 : Int) * 1 * (12500827292505431866887369797040207012500000 : Int) = (14657847430140159155432096695063472929495609 : Int) * 6250413646252715933443684898520103506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK) = N3.frac (14657847430140159155432096695063472929495609) (12500827292505431866887369797040207012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500827292505431866887369797040207012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289232569213 : Int) * 12500827292505431866887369797040207012500000 ≤ (14657847430140159155432096695063472929495609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896251311527245087704574562674128071935584 rfl
  have hInt18 : (14657847430140159155432096695063472929495609 : Int) * 1099511627776 < ((1289232569213 : Int)+1) * 12500827292505431866887369797040207012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11604575980978186779182795234366078940564415 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK)) = N3.frac (1289232569213) 1099511627776 := root129_rdn_cert (1289232569213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P05LogDown = N3.frac (1289232569213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289232569213 : Int) * 1099511627776 = (1289232569213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK)) = q11EdgeS000G007082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P05LogUp_exact : rup (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK) = q11EdgeS000G007082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogArgument = N3.frac (14657847430140159155432096695063472929495609) (6250413646252715933443684898520103506250000) := rfl
  have hInt10 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500827292505431866887369797040207012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657847430140159155432096695063472929495609 : Int) * 1 * (12500827292505431866887369797040207012500000 : Int) = (14657847430140159155432096695063472929495609 : Int) * 6250413646252715933443684898520103506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK) = N3.frac (14657847430140159155432096695063472929495609) (12500827292505431866887369797040207012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500827292505431866887369797040207012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289232569214 : Int)-1) * 12500827292505431866887369797040207012500000 < (14657847430140159155432096695063472929495609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896251311527245087704574562674128071935583 rfl
  have hInt18 : (14657847430140159155432096695063472929495609 : Int) * 1099511627776 ≤ (1289232569214 : Int) * 12500827292505431866887369797040207012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11604575980978186779182795234366078940564416 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK)) = N3.frac (1289232569214) 1099511627776 := root129_rup_cert (1289232569214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P05LogUp = N3.frac (644616284607) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289232569214 : Int) * 549755813888 = (644616284607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P05LogArgument / pow2z q11EdgeS000G007082P05LogK)) = q11EdgeS000G007082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P05LogY_exact : logCoordinate q11EdgeS000G007082P05LogDown = q11EdgeS000G007082P05LogY := by
  have hBridge1 : q11EdgeS000G007082P05LogDown = N3.frac (1289232569213) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289232569213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189720941437 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P05LogDown - (1 : Rat)) = N3.frac (189720941437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289232569213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388744196989 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P05LogDown + (1 : Rat)) = N3.frac (2388744196989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189720941437 : Int) * 1099511627776 * (2388744196989 : Int) = (189720941437 : Int) * 1099511627776 * (2388744196989 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P05LogDown - (1 : Rat)) / (q11EdgeS000G007082P05LogDown + (1 : Rat))) = N3.frac (189720941437) (2388744196989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P05LogDown = ((q11EdgeS000G007082P05LogDown - (1 : Rat)) / (q11EdgeS000G007082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P05LogDown = N3.frac (189720941437) (2388744196989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt23 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189720941437 : Int) * 2388744196989 = (189720941437 : Int) * 2388744196989 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P05LogDown = q11EdgeS000G007082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P05LogH0 : Rat := ((777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444 : Rat) / 776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795)
def q11EdgeS000G007082P05LogH1 : Rat := ((45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721 : Rat) / 136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395)
def q11EdgeS000G007082P05LogH2 : Rat := ((4790152688425547313072368678360736433040750152269385564637031572725153589024 : Rat) / 23842804893429900704442389386394053503695322715080019258970298774625512826995)
def q11EdgeS000G007082P05LogH3 : Rat := ((119973819927681608390387364077329822836572851384525 : Rat) / 835695474881630381191077374456691631794180882457119)
def q11EdgeS000G007082P05LogH4 : Rat := ((2336704946137500779850076 : Rat) / 20922362408378282267775777)
def q11EdgeS000G007082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P05LogP1 : Rat := ((35994035619741583624969 : Rat) / 5706098838648622436666121)
def q11EdgeS000G007082P05LogP2 : Rat := ((1295570600195225887984752593814444162440250961 : Rat) / 32559563956427157708743274329481492147825229186641)
def q11EdgeS000G007082P05LogP3 : Rat := ((46632814331316942907970127623759267030282555798467262243532465845209 : Rat) / 185788090078674550943706930283590027301521995182441708511456873568510489561)
def q11EdgeS000G007082P05LogP4 : Rat := ((1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521 : Rat) / 1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881)
def q11EdgeS000G007082P05LogP5 : Rat := ((60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849 : Rat) / 6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601)
def q11EdgeS000G007082P05LogP6 : Rat := ((2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681 : Rat) / 34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721)
theorem q11EdgeS000G007082P05LogH6_exact : hsum (q11EdgeS000G007082P05LogY ^ 2) 6 0 = q11EdgeS000G007082P05LogH6 := by
  have hBridge1 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt2 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge6 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge8 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P05LogH5_exact : hsum (q11EdgeS000G007082P05LogY ^ 2) 5 1 = q11EdgeS000G007082P05LogH5 := by
  have hBridge1 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt2 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge6 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge8 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35994035619741583624969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5706098838648622436666121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH6)) = q11EdgeS000G007082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 5 0 q11EdgeS000G007082P05LogH6 q11EdgeS000G007082P05LogH5 q11EdgeS000G007082P05LogH6_exact hBridge32
theorem q11EdgeS000G007082P05LogH4_exact : hsum (q11EdgeS000G007082P05LogY ^ 2) 4 2 = q11EdgeS000G007082P05LogH4 := by
  have hBridge1 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt2 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge6 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge8 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogH4 = N3.frac (2336704946137500779850076) (20922362408378282267775777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62767087225134846803327331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35994035619741583624969 : Int) * (1 : Int) * (62767087225134846803327331 : Int) = (35994035619741583624969 : Int) * 5706098838648622436666121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH5) = N3.frac (35994035619741583624969) (62767087225134846803327331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62767087225134846803327331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20922362408378282267775777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62767087225134846803327331 + (35994035619741583624969 : Int) * 9) * (20922362408378282267775777 : Int) = (2336704946137500779850076 : Int) * 9 * 62767087225134846803327331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH5)) = N3.frac (2336704946137500779850076) (20922362408378282267775777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20922362408378282267775777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20922362408378282267775777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2336704946137500779850076 : Int) * 20922362408378282267775777 = (2336704946137500779850076 : Int) * 20922362408378282267775777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH5)) = q11EdgeS000G007082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 4 1 q11EdgeS000G007082P05LogH5 q11EdgeS000G007082P05LogH4 q11EdgeS000G007082P05LogH5_exact hBridge32
theorem q11EdgeS000G007082P05LogH3_exact : hsum (q11EdgeS000G007082P05LogY ^ 2) 3 3 = q11EdgeS000G007082P05LogH3 := by
  have hBridge1 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt2 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge6 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge8 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogH3 = N3.frac (119973819927681608390387364077329822836572851384525) (835695474881630381191077374456691631794180882457119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P05LogH4 = N3.frac (2336704946137500779850076) (20922362408378282267775777) := rfl
  have hInt19 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20922362408378282267775777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119385067840232911598725339208098804542025840351017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35994035619741583624969 : Int) * (2336704946137500779850076 : Int) * (119385067840232911598725339208098804542025840351017 : Int) = (84107441064099541666003552747288327792430147644 : Int) * 5706098838648622436666121 * 20922362408378282267775777 := rfl
  have hBridge23 : ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH4) = N3.frac (84107441064099541666003552747288327792430147644) (119385067840232911598725339208098804542025840351017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119385067840232911598725339208098804542025840351017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (835695474881630381191077374456691631794180882457119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119385067840232911598725339208098804542025840351017 + (84107441064099541666003552747288327792430147644 : Int) * 7) * (835695474881630381191077374456691631794180882457119 : Int) = (119973819927681608390387364077329822836572851384525 : Int) * 7 * 119385067840232911598725339208098804542025840351017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH4)) = N3.frac (119973819927681608390387364077329822836572851384525) (835695474881630381191077374456691631794180882457119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (835695474881630381191077374456691631794180882457119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (835695474881630381191077374456691631794180882457119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119973819927681608390387364077329822836572851384525 : Int) * 835695474881630381191077374456691631794180882457119 = (119973819927681608390387364077329822836572851384525 : Int) * 835695474881630381191077374456691631794180882457119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH4)) = q11EdgeS000G007082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 3 2 q11EdgeS000G007082P05LogH4 q11EdgeS000G007082P05LogH3 q11EdgeS000G007082P05LogH4_exact hBridge32
theorem q11EdgeS000G007082P05LogH2_exact : hsum (q11EdgeS000G007082P05LogY ^ 2) 2 4 = q11EdgeS000G007082P05LogH2 := by
  have hBridge1 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt2 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge6 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge8 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogH2 = N3.frac (4790152688425547313072368678360736433040750152269385564637031572725153589024) (23842804893429900704442389386394053503695322715080019258970298774625512826995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P05LogH3 = N3.frac (119973819927681608390387364077329822836572851384525) (835695474881630381191077374456691631794180882457119) := rfl
  have hInt19 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (835695474881630381191077374456691631794180882457119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4768560978685980140888477877278810700739064543016003851794059754925102565399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35994035619741583624969 : Int) * (119973819927681608390387364077329822836572851384525 : Int) * (4768560978685980140888477877278810700739064543016003851794059754925102565399 : Int) = (4318341947913434436778160216385146460337121850676342568594363560010204725 : Int) * 5706098838648622436666121 * 835695474881630381191077374456691631794180882457119 := rfl
  have hBridge23 : ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH3) = N3.frac (4318341947913434436778160216385146460337121850676342568594363560010204725) (4768560978685980140888477877278810700739064543016003851794059754925102565399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4768560978685980140888477877278810700739064543016003851794059754925102565399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23842804893429900704442389386394053503695322715080019258970298774625512826995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4768560978685980140888477877278810700739064543016003851794059754925102565399 + (4318341947913434436778160216385146460337121850676342568594363560010204725 : Int) * 5) * (23842804893429900704442389386394053503695322715080019258970298774625512826995 : Int) = (4790152688425547313072368678360736433040750152269385564637031572725153589024 : Int) * 5 * 4768560978685980140888477877278810700739064543016003851794059754925102565399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH3)) = N3.frac (4790152688425547313072368678360736433040750152269385564637031572725153589024) (23842804893429900704442389386394053503695322715080019258970298774625512826995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23842804893429900704442389386394053503695322715080019258970298774625512826995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23842804893429900704442389386394053503695322715080019258970298774625512826995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4790152688425547313072368678360736433040750152269385564637031572725153589024 : Int) * 23842804893429900704442389386394053503695322715080019258970298774625512826995 = (4790152688425547313072368678360736433040750152269385564637031572725153589024 : Int) * 23842804893429900704442389386394053503695322715080019258970298774625512826995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH3)) = q11EdgeS000G007082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 2 3 q11EdgeS000G007082P05LogH3 q11EdgeS000G007082P05LogH2 q11EdgeS000G007082P05LogH3_exact hBridge32
theorem q11EdgeS000G007082P05LogH1_exact : hsum (q11EdgeS000G007082P05LogY ^ 2) 1 5 = q11EdgeS000G007082P05LogH1 := by
  have hBridge1 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt2 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge6 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge8 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogH1 = N3.frac (45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721) (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P05LogH2 = N3.frac (4790152688425547313072368678360736433040750152269385564637031572725153589024) (23842804893429900704442389386394053503695322715080019258970298774625512826995) := rfl
  have hInt19 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23842804893429900704442389386394053503695322715080019258970298774625512826995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35994035619741583624969 : Int) * (4790152688425547313072368678360736433040750152269385564637031572725153589024 : Int) * (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) = (172416926491190057811134200719312326787069740011918684138004710903922617911012765994331698370740256 : Int) * 5706098838648622436666121 * 23842804893429900704442389386394053503695322715080019258970298774625512826995 := rfl
  have hBridge23 : ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH2) = N3.frac (172416926491190057811134200719312326787069740011918684138004710903922617911012765994331698370740256) (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 + (172416926491190057811134200719312326787069740011918684138004710903922617911012765994331698370740256 : Int) * 3) * (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) = (45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721 : Int) * 3 * 136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH2)) = N3.frac (45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721) (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721 : Int) * 136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 = (45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721 : Int) * 136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH2)) = q11EdgeS000G007082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 1 4 q11EdgeS000G007082P05LogH2 q11EdgeS000G007082P05LogH1 q11EdgeS000G007082P05LogH2_exact hBridge32
theorem q11EdgeS000G007082P05LogH0_exact : hsum (q11EdgeS000G007082P05LogY ^ 2) 0 6 = q11EdgeS000G007082P05LogH0 := by
  have hBridge1 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt2 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge6 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge8 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P05LogH0 = N3.frac (777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444) (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P05LogH1 = N3.frac (45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721) (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395) := rfl
  have hInt19 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35994035619741583624969 : Int) * (45522217363999872874812972582124845400171414656841415852746141712029092677551090779146686594920985721 : Int) * (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) = (1638528313289430243536911844572031067383996758768346407333329158111446668684161153457114691873115374969911260194109868067649 : Int) * 5706098838648622436666121 * 136049401312526048451005515144216599220153034750488491505824411003375510178920234039457064689650736395 := rfl
  have hBridge23 : ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH1) = N3.frac (1638528313289430243536911844572031067383996758768346407333329158111446668684161153457114691873115374969911260194109868067649) (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 + (1638528313289430243536911844572031067383996758768346407333329158111446668684161153457114691873115374969911260194109868067649 : Int) * 1) * (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) = (777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444 : Int) * 1 * 776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH1)) = N3.frac (777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444) (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444 : Int) * 776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 = (777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444 : Int) * 776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P05LogY ^ 2) * q11EdgeS000G007082P05LogH1)) = q11EdgeS000G007082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 0 5 q11EdgeS000G007082P05LogH1 q11EdgeS000G007082P05LogH0 q11EdgeS000G007082P05LogH1_exact hBridge32
theorem q11EdgeS000G007082P05LogP0_exact : (q11EdgeS000G007082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P05LogP0 := by
  have hBridge1 : q11EdgeS000G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P05LogP1_exact : (q11EdgeS000G007082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P05LogP1 := by
  have hBridge1 : q11EdgeS000G007082P05LogP1 = N3.frac (35994035619741583624969) (5706098838648622436666121) := rfl
  have hBridge2 : q11EdgeS000G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt4 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge8 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge10 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35994035619741583624969 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 1 * 5706098838648622436666121 := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogP0 * (q11EdgeS000G007082P05LogY ^ 2)) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35994035619741583624969 : Int) * 5706098838648622436666121 = (35994035619741583624969 : Int) * 5706098838648622436666121 := rfl
  have hBridge19 : (q11EdgeS000G007082P05LogP0 * (q11EdgeS000G007082P05LogY ^ 2)) = q11EdgeS000G007082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 0 q11EdgeS000G007082P05LogP0 q11EdgeS000G007082P05LogP1 q11EdgeS000G007082P05LogP0_exact hBridge19
theorem q11EdgeS000G007082P05LogP2_exact : (q11EdgeS000G007082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P05LogP2 := by
  have hBridge1 : q11EdgeS000G007082P05LogP2 = N3.frac (1295570600195225887984752593814444162440250961) (32559563956427157708743274329481492147825229186641) := rfl
  have hBridge2 : q11EdgeS000G007082P05LogP1 = N3.frac (35994035619741583624969) (5706098838648622436666121) := rfl
  have hBridge3 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt4 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge8 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge10 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge9.trans hBridge8
  have hInt11 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32559563956427157708743274329481492147825229186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35994035619741583624969 : Int) * (35994035619741583624969 : Int) * (32559563956427157708743274329481492147825229186641 : Int) = (1295570600195225887984752593814444162440250961 : Int) * 5706098838648622436666121 * 5706098838648622436666121 := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogP1 * (q11EdgeS000G007082P05LogY ^ 2)) = N3.frac (1295570600195225887984752593814444162440250961) (32559563956427157708743274329481492147825229186641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32559563956427157708743274329481492147825229186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32559563956427157708743274329481492147825229186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1295570600195225887984752593814444162440250961 : Int) * 32559563956427157708743274329481492147825229186641 = (1295570600195225887984752593814444162440250961 : Int) * 32559563956427157708743274329481492147825229186641 := rfl
  have hBridge19 : (q11EdgeS000G007082P05LogP1 * (q11EdgeS000G007082P05LogY ^ 2)) = q11EdgeS000G007082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 1 q11EdgeS000G007082P05LogP1 q11EdgeS000G007082P05LogP2 q11EdgeS000G007082P05LogP1_exact hBridge19
theorem q11EdgeS000G007082P05LogP3_exact : (q11EdgeS000G007082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P05LogP3 := by
  have hBridge1 : q11EdgeS000G007082P05LogP3 = N3.frac (46632814331316942907970127623759267030282555798467262243532465845209) (185788090078674550943706930283590027301521995182441708511456873568510489561) := rfl
  have hBridge2 : q11EdgeS000G007082P05LogP2 = N3.frac (1295570600195225887984752593814444162440250961) (32559563956427157708743274329481492147825229186641) := rfl
  have hBridge3 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt4 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge8 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge10 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge9.trans hBridge8
  have hInt11 : (32559563956427157708743274329481492147825229186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185788090078674550943706930283590027301521995182441708511456873568510489561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1295570600195225887984752593814444162440250961 : Int) * (35994035619741583624969 : Int) * (185788090078674550943706930283590027301521995182441708511456873568510489561 : Int) = (46632814331316942907970127623759267030282555798467262243532465845209 : Int) * 32559563956427157708743274329481492147825229186641 * 5706098838648622436666121 := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogP2 * (q11EdgeS000G007082P05LogY ^ 2)) = N3.frac (46632814331316942907970127623759267030282555798467262243532465845209) (185788090078674550943706930283590027301521995182441708511456873568510489561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185788090078674550943706930283590027301521995182441708511456873568510489561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185788090078674550943706930283590027301521995182441708511456873568510489561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46632814331316942907970127623759267030282555798467262243532465845209 : Int) * 185788090078674550943706930283590027301521995182441708511456873568510489561 = (46632814331316942907970127623759267030282555798467262243532465845209 : Int) * 185788090078674550943706930283590027301521995182441708511456873568510489561 := rfl
  have hBridge19 : (q11EdgeS000G007082P05LogP2 * (q11EdgeS000G007082P05LogY ^ 2)) = q11EdgeS000G007082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 2 q11EdgeS000G007082P05LogP2 q11EdgeS000G007082P05LogP3 q11EdgeS000G007082P05LogP2_exact hBridge19
theorem q11EdgeS000G007082P05LogP4_exact : (q11EdgeS000G007082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P05LogP4 := by
  have hBridge1 : q11EdgeS000G007082P05LogP4 = N3.frac (1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521) (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881) := rfl
  have hBridge2 : q11EdgeS000G007082P05LogP3 = N3.frac (46632814331316942907970127623759267030282555798467262243532465845209) (185788090078674550943706930283590027301521995182441708511456873568510489561) := rfl
  have hBridge3 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt4 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge8 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge10 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge9.trans hBridge8
  have hInt11 : (185788090078674550943706930283590027301521995182441708511456873568510489561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46632814331316942907970127623759267030282555798467262243532465845209 : Int) * (35994035619741583624969 : Int) * (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 : Int) = (1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521 : Int) * 185788090078674550943706930283590027301521995182441708511456873568510489561 * 5706098838648622436666121 := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogP3 * (q11EdgeS000G007082P05LogY ^ 2)) = N3.frac (1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521) (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521 : Int) * 1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 = (1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521 : Int) * 1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 := rfl
  have hBridge19 : (q11EdgeS000G007082P05LogP3 * (q11EdgeS000G007082P05LogY ^ 2)) = q11EdgeS000G007082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 3 q11EdgeS000G007082P05LogP3 q11EdgeS000G007082P05LogP4 q11EdgeS000G007082P05LogP3_exact hBridge19
theorem q11EdgeS000G007082P05LogP5_exact : (q11EdgeS000G007082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P05LogP5 := by
  have hBridge1 : q11EdgeS000G007082P05LogP5 = N3.frac (60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849) (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601) := rfl
  have hBridge2 : q11EdgeS000G007082P05LogP4 = N3.frac (1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521) (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881) := rfl
  have hBridge3 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt4 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge8 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge10 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge9.trans hBridge8
  have hInt11 : (1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1678503180090217841701990564978906591574115624459709008024474790563985640196500272661423521 : Int) * (35994035619741583624969 : Int) * (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 : Int) = (60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849 : Int) * 1060125205032670507410432585539350123793400270783027206538891514312016962433144680826938166412862881 * 5706098838648622436666121 := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogP4 * (q11EdgeS000G007082P05LogY ^ 2)) = N3.frac (60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849) (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849 : Int) * 6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 = (60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849 : Int) * 6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 := rfl
  have hBridge19 : (q11EdgeS000G007082P05LogP4 * (q11EdgeS000G007082P05LogY ^ 2)) = q11EdgeS000G007082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 4 q11EdgeS000G007082P05LogP4 q11EdgeS000G007082P05LogP5 q11EdgeS000G007082P05LogP4_exact hBridge19
theorem q11EdgeS000G007082P05LogP6_exact : (q11EdgeS000G007082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P05LogP6 := by
  have hBridge1 : q11EdgeS000G007082P05LogP6 = N3.frac (2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681) (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721) := rfl
  have hBridge2 : q11EdgeS000G007082P05LogP5 = N3.frac (60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849) (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601) := rfl
  have hBridge3 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hInt4 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge8 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge10 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge9.trans hBridge8
  have hInt11 : (6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60416103252016823100504049954558939420592696956428774681825274523585357356496146520315872971786049842910939495849 : Int) * (35994035619741583624969 : Int) * (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 : Int) = (2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681 : Int) * 6049179201259053928031001631226899691165733852647751181523685187557652167375738776604214591517627409384637659957300751154601 * 5706098838648622436666121 := rfl
  have hBridge15 : (q11EdgeS000G007082P05LogP5 * (q11EdgeS000G007082P05LogY ^ 2)) = N3.frac (2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681) (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681 : Int) * 34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 = (2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681 : Int) * 34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 := rfl
  have hBridge19 : (q11EdgeS000G007082P05LogP5 * (q11EdgeS000G007082P05LogY ^ 2)) = q11EdgeS000G007082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05LogY ^ 2) 5 q11EdgeS000G007082P05LogP5 q11EdgeS000G007082P05LogP6 q11EdgeS000G007082P05LogP5_exact hBridge19
def q11EdgeS000G007082P05LogPositive : QI := ⟨((234286193803 : Rat) / 274877906944), ((468572387607 : Rat) / 549755813888)⟩
theorem q11EdgeS000G007082P05LogPositive_exact : logPos q11EdgeS000G007082P05LogArgument q11EdgeS000G007082P05LogK = q11EdgeS000G007082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P05LogArgument q11EdgeS000G007082P05LogK q11EdgeS000G007082P05LogDown q11EdgeS000G007082P05LogUp q11EdgeS000G007082P05LogY q11EdgeS000G007082P05LogH0 q11EdgeS000G007082P05LogP6 q11EdgeS000G007082P05LogPositive
    q11EdgeS000G007082P05LogDown_exact q11EdgeS000G007082P05LogUp_exact q11EdgeS000G007082P05LogY_exact q11EdgeS000G007082P05LogH0_exact q11EdgeS000G007082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P05LogDown = N3.frac (1289232569213) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P05LogUp = N3.frac (644616284607) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G007082P05LogY = N3.frac (189720941437) (2388744196989) := rfl
  have hBridge7 : q11EdgeS000G007082P05LogH0 = N3.frac (777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444) (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795) := rfl
  have hBridge8 : q11EdgeS000G007082P05LogP6 = N3.frac (2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681) (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289232569213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289232569212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388744196989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388744196988 rfl
  have hInt15 : (0 : Int) * 2388744196989 ≤ (189720941437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189720941437 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G007082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189720941437 : Int) * (777949859141534684340848787852024158100319841181896414702872928228010141481903970817664653936635299579331744288047706266241444 : Int) * (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 : Int) = (147593379667113500942134453826946312320860009759839710558444020571999016235130387642755912814617257180317348593667758139599770927226315028 : Int) * 2388744196989 * 776311330828245254097311876007452127032935844423128068295539599069898694813219809664207539244762184204361833027853596398173795 := rfl
  have hBridge21 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0) = N3.frac (147593379667113500942134453826946312320860009759839710558444020571999016235130387642755912814617257180317348593667758139599770927226315028) (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (147593379667113500942134453826946312320860009759839710558444020571999016235130387642755912814617257180317348593667758139599770927226315028 : Int) * (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 : Int) = (295186759334227001884268907653892624641720019519679421116888041143998032470260775285511825629234514360634697187335516279199541854452630056 : Int) * 1 * 1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) = N3.frac (295186759334227001884268907653892624641720019519679421116888041143998032470260775285511825629234514360634697187335516279199541854452630056) (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82452795630251444781677672647066760326154010903627896605547489370688145639810985628178862431721030188170177244326411842508816056704499631474922077196010260337069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189720941437 : Int) * (2174619372459078857122896815953192808116044034364057411669580867313591524959249972683612122434562060774372540363154016163888134748253681 : Int) * (82452795630251444781677672647066760326154010903627896605547489370688145639810985628178862431721030188170177244326411842508816056704499631474922077196010260337069 : Int) = (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597 : Int) * 2388744196989 * 34517214415081689109067701160496636065263656986016655860616486339141874633109384482637872698526558383033915701665139373325344216340582246887889972721 := rfl
  have hBridge31 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) = N3.frac (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597) (82452795630251444781677672647066760326154010903627896605547489370688145639810985628178862431721030188170177244326411842508816056704499631474922077196010260337069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388744196989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189720941437 : Int) * (189720941437 : Int) * (5706098838648622436666121 : Int) = (35994035619741583624969 : Int) * 2388744196989 * 2388744196989 := rfl
  have hBridge36 : (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) = N3.frac (35994035619741583624969) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G007082P05LogY ^ 2) = (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogY) := pow_two q11EdgeS000G007082P05LogY
  have hBridge38 : (q11EdgeS000G007082P05LogY ^ 2) = N3.frac (35994035619741583624969) (5706098838648622436666121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5706098838648622436666121 - (35994035619741583624969 : Int) * 1) * (5706098838648622436666121 : Int) = (5670104803028880853041152 : Int) * 1 * 5706098838648622436666121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2)) = N3.frac (5670104803028880853041152) (5706098838648622436666121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82452795630251444781677672647066760326154010903627896605547489370688145639810985628178862431721030188170177244326411842508816056704499631474922077196010260337069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5706098838648622436666121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81932683913510588080201241960334939369415767569596006150992020141352855426941145788297503582529705709621748368923634159387305355272711121433306689972996698800128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5670104803028880853041152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597 : Int) * 5706098838648622436666121 * (81932683913510588080201241960334939369415767569596006150992020141352855426941145788297503582529705709621748368923634159387305355272711121433306689972996698800128 : Int) = (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597 : Int) * 82452795630251444781677672647066760326154010903627896605547489370688145639810985628178862431721030188170177244326411842508816056704499631474922077196010260337069 * (5670104803028880853041152 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))) = N3.frac (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597) (81932683913510588080201241960334939369415767569596006150992020141352855426941145788297503582529705709621748368923634159387305355272711121433306689972996698800128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81932683913510588080201241960334939369415767569596006150992020141352855426941145788297503582529705709621748368923634159387305355272711121433306689972996698800128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597 : Int) * (40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 : Int) = (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597 : Int) * 1 * 81932683913510588080201241960334939369415767569596006150992020141352855426941145788297503582529705709621748368923634159387305355272711121433306689972996698800128 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2)))) = N3.frac (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597) (40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G007082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G007082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G007082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G007082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644616284607 : Int) * 1099511627776 - (1289232569213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G007082P05LogUp - q11EdgeS000G007082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289232569213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289232569213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289232569213 : Int) = (1 : Int) * 1099511627776 * (1289232569213 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G007082P05LogUp - q11EdgeS000G007082P05LogDown) / q11EdgeS000G007082P05LogDown) = N3.frac (1) (1289232569213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((295186759334227001884268907653892624641720019519679421116888041143998032470260775285511825629234514360634697187335516279199541854452630056 : Int) * 40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 - (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597 : Int) * 1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255) * (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) = (2510609792837137436867138466575754149785989847034302607179042017900862196020006322466547341898452886571168449848947947101938447583686829519293143326237585638451923 : Int) * 1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 * 40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) = N3.frac (2510609792837137436867138466575754149785989847034302607179042017900862196020006322466547341898452886571168449848947947101938447583686829519293143326237585638451923) (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G007082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2510609792837137436867138466575754149785989847034302607179042017900862196020006322466547341898452886571168449848947947101938447583686829519293143326237585638451923 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640) * (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 : Int) = (1282020187047124345394857452139088756320964097205442835196547874398973631456217114501852395397784470136212829860896413884308173097005498662610676660268484724520221823144337265763 : Int) * 15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) + ((q11EdgeS000G007082P05LogK : Rat) * L2.lo)) = N3.frac (1282020187047124345394857452139088756320964097205442835196547874398973631456217114501852395397784470136212829860896413884308173097005498662610676660268484724520221823144337265763) (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((295186759334227001884268907653892624641720019519679421116888041143998032470260775285511825629234514360634697187335516279199541854452630056 : Int) * 40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 + (412570834610074590531177997131249460081753568543696551737070352121937565220933387878951425210030822596916767600658861813240372206792601351020679597 : Int) * 1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255) * (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) = (2510609792837455116409788224010463156843780909118565557426820664245699740191140214391767460607119679168580173582347573012990954907283024605892373629277871561741613 : Int) * 1854409186572778629778633519316914366569150352841679691440135489510676169023183933577874860068269147231522006707320237598411364643337703255 * 40966341956755294040100620980167469684707883784798003075496010070676427713470572894148751791264852854810874184461817079693652677636355560716653344986498349400064 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) = N3.frac (2510609792837455116409788224010463156843780909118565557426820664245699740191140214391767460607119679168580173582347573012990954907283024605892373629277871561741613) (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289232569213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2510609792837455116409788224010463156843780909118565557426820664245699740191140214391767460607119679168580173582347573012990954907283024605892373629277871561741613 : Int) * 1289232569213 + (1 : Int) * 15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640) * (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) = (2510609792849688783189536647493978430087995485447341836192330104154219808905519435161766016655262438274895118577704034006187344894023442745076296019955341383406893 : Int) * 15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 * 1289232569213 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) + ((q11EdgeS000G007082P05LogUp - q11EdgeS000G007082P05LogDown) / q11EdgeS000G007082P05LogDown)) = N3.frac (2510609792849688783189536647493978430087995485447341836192330104154219808905519435161766016655262438274895118577704034006187344894023442745076296019955341383406893) (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G007082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2510609792849688783189536647493978430087995485447341836192330104154219808905519435161766016655262438274895118577704034006187344894023442745076296019955341383406893 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640) * (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 : Int) = (1282020187048321335058760709754328383063083350124678418009992071244076403603355622017991339968945332321497819996889709101188121128560141607086347376993619825440983078200699595677 : Int) * 15772041653350788205438739077364475828612535257147231184065963877210424669686170564247269439636968349102186561017799575682056280889996890875911537819801864519024640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) + ((q11EdgeS000G007082P05LogUp - q11EdgeS000G007082P05LogDown) / q11EdgeS000G007082P05LogDown)) + ((q11EdgeS000G007082P05LogK : Rat) * L2.hi)) = N3.frac (1282020187048321335058760709754328383063083350124678418009992071244076403603355622017991339968945332321497819996889709101188121128560141607086347376993619825440983078200699595677) (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937144775212 : Int) * 1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 ≤ (1282020187047124345394857452139088756320964097205442835196547874398973631456217114501852395397784470136212829860896413884308173097005498662610676660268484724520221823144337265763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333279525056367144880103234096524914372100731422152377235106261709160950946669124195891840300242228481824539992894027490481710854463797395922050749403620626028657675813244633088 rfl
  have hInt114 : (1282020187047124345394857452139088756320964097205442835196547874398973631456217114501852395397784470136212829860896413884308173097005498662610676660268484724520221823144337265763 : Int) * 1099511627776 < ((937144775212 : Int)+1) * 1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170859579152654252275538233700227617500890378153808848662297825091454805058252842761893712643652000367794997457686528967233922622746904630055230613111053037971342324186755366911 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) + ((q11EdgeS000G007082P05LogK : Rat) * L2.lo))) = N3.frac (937144775212) 1099511627776 := root129_rdn_cert (937144775212 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937144775214 : Int)-1) * 1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 < (1282020187048321335058760709754328383063083350124678418009992071244076403603355622017991339968945332321497819996889709101188121128560141607086347376993619825440983078200699595677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145244474636663678045651669825971939636865142676269761437614912418840174542888693261824134642652018518296633076100083181698553148171391945774652173789190902122313664803322724351 rfl
  have hInt118 : (1282020187048321335058760709754328383063083350124678418009992071244076403603355622017991339968945332321497819996889709101188121128560141607086347376993619825440983078200699595677 : Int) * 1099511627776 ≤ (937144775214 : Int) * 1504139104209021397155641467796752531872991109575961225897404086800615756004921966957785552943894228849619537450580556457715633477210702025977281362514673664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1358894629572357719109989797970780592236125966899691464459789174381775581462033273695961418301242210331322904374480473276017080329039310080202629188725482761877686335196677275648 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) + ((q11EdgeS000G007082P05LogUp - q11EdgeS000G007082P05LogDown) / q11EdgeS000G007082P05LogDown)) + ((q11EdgeS000G007082P05LogK : Rat) * L2.hi))) = N3.frac (937144775214) 1099511627776 := root129_rup_cert (937144775214 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G007082P05LogPositive.lo = N3.frac (234286193803) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G007082P05LogPositive.hi = N3.frac (468572387607) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937144775212 : Int) * 274877906944 = (234286193803 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) + ((q11EdgeS000G007082P05LogK : Rat) * L2.lo))) = q11EdgeS000G007082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937144775214 : Int) * 549755813888 = (468572387607 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P05LogY * q11EdgeS000G007082P05LogP6) / ((1 : Rat) - (q11EdgeS000G007082P05LogY ^ 2))))) + ((q11EdgeS000G007082P05LogUp - q11EdgeS000G007082P05LogDown) / q11EdgeS000G007082P05LogDown)) + ((q11EdgeS000G007082P05LogK : Rat) * L2.hi))) = q11EdgeS000G007082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G007082P05LogValue : QI := ⟨((234286193803 : Rat) / 274877906944), ((468572387607 : Rat) / 549755813888)⟩
theorem q11EdgeS000G007082P05LogValue_exact : logI q11EdgeS000G007082P05LogArgument = q11EdgeS000G007082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P05LogArgument q11EdgeS000G007082P05LogK q11EdgeS000G007082P05LogPositive q11EdgeS000G007082P05LogValue q11EdgeS000G007082P05LogK_exact q11EdgeS000G007082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P05LogArgument = N3.frac (14657847430140159155432096695063472929495609) (6250413646252715933443684898520103506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250413646252715933443684898520103506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250413646252715933443684898520103506249999 rfl
  have hInt7 : (0 : Int) * 6250413646252715933443684898520103506250000 < (14657847430140159155432096695063472929495609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14657847430140159155432096695063472929495608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P05LogPositive.lo = N3.frac (234286193803) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G007082P05LogPositive.hi = N3.frac (468572387607) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G007082P05LogValue.lo = N3.frac (234286193803) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G007082P05LogValue.hi = N3.frac (468572387607) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (234286193803 : Int) * 274877906944 = (234286193803 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G007082P05LogPositive.lo = q11EdgeS000G007082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (468572387607 : Int) * 549755813888 = (468572387607 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G007082P05LogPositive.hi = q11EdgeS000G007082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P05AtanMagnitude : Rat := ((3828415187375616877397 : Rat) / 32933010975000000000)
def q11EdgeS000G007082P05AtanReduced : Rat := ((32933010975000000000 : Rat) / 3828415187375616877397)
def q11EdgeS000G007082P05AtanRatio : Rat := ((32933010975000000000 : Rat) / 3828415187375616877397)
def q11EdgeS000G007082P05AtanDown : Rat := ((4729140745 : Rat) / 549755813888)
def q11EdgeS000G007082P05AtanUp : Rat := ((9458281491 : Rat) / 1099511627776)
def q11EdgeS000G007082P05AtanIndex : Nat := 0
theorem q11EdgeS000G007082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P05AtanArgument = q11EdgeS000G007082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P05AtanArgument = N3.frac (3828415187375616877397) (32933010975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt5 : (0 : Int) * 32933010975000000000 ≤ (3828415187375616877397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828415187375616877397 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P05AtanMagnitude = N3.frac (3828415187375616877397) (32933010975000000000) := rfl
  have hInt8 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828415187375616877397 : Int) * 32933010975000000000 = (3828415187375616877397 : Int) * 32933010975000000000 := rfl
  have hBridge11 : q11EdgeS000G007082P05AtanArgument = q11EdgeS000G007082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P05AtanMagnitude = q11EdgeS000G007082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P05AtanMagnitude = N3.frac (3828415187375616877397) (32933010975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt5 : (1 : Int) * 32933010975000000000 < (3828415187375616877397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3795482176400616877396 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32933010975000000000 * (3828415187375616877397 : Int) = (32933010975000000000 : Int) * 1 * (3828415187375616877397 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P05AtanMagnitude) = N3.frac (32933010975000000000) (3828415187375616877397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P05AtanReduced = N3.frac (32933010975000000000) (3828415187375616877397) := rfl
  have hInt14 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32933010975000000000 : Int) * 3828415187375616877397 = (32933010975000000000 : Int) * 3828415187375616877397 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P05AtanMagnitude) = q11EdgeS000G007082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P05AtanIndex_exact : atIdx q11EdgeS000G007082P05AtanReduced = q11EdgeS000G007082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P05AtanReduced = N3.frac (32933010975000000000) (3828415187375616877397) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828415187375616877397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828415187375616877396 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32933010975000000000 : Int) * 8 < (1 : Int) * 3828415187375616877397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3564951099575616877396 rfl
  have hBridge13 : q11EdgeS000G007082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P05AtanIndex]
theorem q11EdgeS000G007082P05AtanRatio_exact : (q11EdgeS000G007082P05AtanReduced - (q11EdgeS000G007082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P05AtanReduced * ((q11EdgeS000G007082P05AtanIndex : Rat) / 4)) = q11EdgeS000G007082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P05AtanReduced = N3.frac (32933010975000000000) (3828415187375616877397) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32933010975000000000 : Int) * 1 - (0 : Int) * 3828415187375616877397) * (3828415187375616877397 : Int) = (32933010975000000000 : Int) * 3828415187375616877397 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P05AtanReduced - ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (32933010975000000000) (3828415187375616877397) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32933010975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828415187375616877397 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P05AtanReduced * ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P05AtanReduced * ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32933010975000000000 : Int) * 1 * (3828415187375616877397 : Int) = (32933010975000000000 : Int) * 3828415187375616877397 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P05AtanReduced - ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P05AtanReduced * ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32933010975000000000) (3828415187375616877397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P05AtanRatio = N3.frac (32933010975000000000) (3828415187375616877397) := rfl
  have hInt35 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828415187375616877397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32933010975000000000 : Int) * 3828415187375616877397 = (32933010975000000000 : Int) * 3828415187375616877397 := rfl
  have hBridge38 : ((q11EdgeS000G007082P05AtanReduced - ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P05AtanReduced * ((q11EdgeS000G007082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P05AtanDown_exact : rdn q11EdgeS000G007082P05AtanRatio = q11EdgeS000G007082P05AtanDown := by
  have hBridge1 : q11EdgeS000G007082P05AtanRatio = N3.frac (32933010975000000000) (3828415187375616877397) := rfl
  have hInt2 : 0 < (3828415187375616877397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9458281490 : Int) * 3828415187375616877397 ≤ (32933010975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1897444052784355518470 rfl
  have hInt4 : (32933010975000000000 : Int) * 1099511627776 < ((9458281490 : Int)+1) * 3828415187375616877397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930971134591261358926 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P05AtanRatio) = N3.frac (9458281490) 1099511627776 := root129_rdn_cert (9458281490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9458281490 : Int) * 549755813888 = (4729140745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P05AtanRatio) = q11EdgeS000G007082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P05AtanUp_exact : rup q11EdgeS000G007082P05AtanRatio = q11EdgeS000G007082P05AtanUp := by
  have hBridge1 : q11EdgeS000G007082P05AtanRatio = N3.frac (32933010975000000000) (3828415187375616877397) := rfl
  have hInt2 : 0 < (3828415187375616877397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9458281491 : Int)-1) * 3828415187375616877397 < (32933010975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1897444052784355518469 rfl
  have hInt4 : (32933010975000000000 : Int) * 1099511627776 ≤ (9458281491 : Int) * 3828415187375616877397 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1930971134591261358927 rfl
  have hBridge5 : (rup q11EdgeS000G007082P05AtanRatio) = N3.frac (9458281491) 1099511627776 := root129_rup_cert (9458281491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P05AtanUp = N3.frac (9458281491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9458281491 : Int) * 1099511627776 = (9458281491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P05AtanRatio) = q11EdgeS000G007082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P05AtanH0 : Rat := ((249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS000G007082P05AtanH1 : Rat := ((275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713 : Rat) / (99 * 2 ^ 312))
def q11EdgeS000G007082P05AtanH2 : Rat := ((2732947100528428509271521524500606290822147749512603063503051009500349091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G007082P05AtanH3 : Rat := ((9042520943498492562010486482386924277393243911839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G007082P05AtanH4 : Rat := ((3324344720990556058046759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G007082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P05AtanP1 : Rat := ((22364772186019155025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G007082P05AtanP2 : Rat := ((500183034932536014136684636214982750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G007082P05AtanP3 : Rat := ((11186479627577828853946135954938563085271588016212790640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G007082P05AtanP4 : Rat := ((250183068434322542599931041748327584611158604970409191577131378066290937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G007082P05AtanP5 : Rat := ((5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G007082P05AtanP6 : Rat := ((125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G007082P05AtanH6_exact : hsum (-q11EdgeS000G007082P05AtanDown ^ 2) 6 0 = q11EdgeS000G007082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge8 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (-22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P05AtanH5_exact : hsum (-q11EdgeS000G007082P05AtanDown ^ 2) 5 1 = q11EdgeS000G007082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge8 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (-22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22364772186019155025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH6)) = q11EdgeS000G007082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P05AtanDown ^ 2) 5 0 q11EdgeS000G007082P05AtanH6 q11EdgeS000G007082P05AtanH5 q11EdgeS000G007082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8d46e68848974d8 : q11EdgeS000G007082P05AtanH4 = N3.frac (3324344720990556058046759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanH4_exact : hsum (-q11EdgeS000G007082P05AtanDown ^ 2) 4 2 = q11EdgeS000G007082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge8 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (-22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P05AtanH4 = N3.frac (3324344720990556058046759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8d46e68848974d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22364772186019155025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-22364772186019155025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH5) = N3.frac (-22364772186019155025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-22364772186019155025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324344720990556058046759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH5)) = N3.frac (3324344720990556058046759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324344720990556058046759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324344720990556058046759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH5)) = q11EdgeS000G007082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P05AtanDown ^ 2) 4 1 q11EdgeS000G007082P05AtanH5 q11EdgeS000G007082P05AtanH4 q11EdgeS000G007082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_868ad48e0da09805 : q11EdgeS000G007082P05AtanH3 = N3.frac (9042520943498492562010486482386924277393243911839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanH3_exact : hsum (-q11EdgeS000G007082P05AtanDown ^ 2) 3 3 = q11EdgeS000G007082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge8 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (-22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P05AtanH3 = N3.frac (9042520943498492562010486482386924277393243911839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_868ad48e0da09805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P05AtanH4 = N3.frac (3324344720990556058046759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8d46e68848974d8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22364772186019155025 : Int) * (3324344720990556058046759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-74348212352749196401917149296700961119813975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH4) = N3.frac (-74348212352749196401917149296700961119813975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-74348212352749196401917149296700961119813975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042520943498492562010486482386924277393243911839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH4)) = N3.frac (9042520943498492562010486482386924277393243911839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042520943498492562010486482386924277393243911839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042520943498492562010486482386924277393243911839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH4)) = q11EdgeS000G007082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P05AtanDown ^ 2) 3 2 q11EdgeS000G007082P05AtanH4 q11EdgeS000G007082P05AtanH3 q11EdgeS000G007082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bbaa473f996236a0 : q11EdgeS000G007082P05AtanH2 = N3.frac (2732947100528428509271521524500606290822147749512603063503051009500349091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanH2_exact : hsum (-q11EdgeS000G007082P05AtanDown ^ 2) 2 4 = q11EdgeS000G007082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge8 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (-22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P05AtanH2 = N3.frac (2732947100528428509271521524500606290822147749512603063503051009500349091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbaa473f996236a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P05AtanH3 = N3.frac (9042520943498492562010486482386924277393243911839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_868ad48e0da09805
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22364772186019155025 : Int) * (9042520943498492562010486482386924277393243911839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-28890560126950110528359392219157669698280693374002468261716624834425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH3) = N3.frac (-28890560126950110528359392219157669698280693374002468261716624834425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-28890560126950110528359392219157669698280693374002468261716624834425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732947100528428509271521524500606290822147749512603063503051009500349091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH3)) = N3.frac (2732947100528428509271521524500606290822147749512603063503051009500349091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732947100528428509271521524500606290822147749512603063503051009500349091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732947100528428509271521524500606290822147749512603063503051009500349091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH3)) = q11EdgeS000G007082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P05AtanDown ^ 2) 2 3 q11EdgeS000G007082P05AtanH3 q11EdgeS000G007082P05AtanH2 q11EdgeS000G007082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b245ca00483633bd : q11EdgeS000G007082P05AtanH1 = N3.frac (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanH1_exact : hsum (-q11EdgeS000G007082P05AtanDown ^ 2) 1 5 = q11EdgeS000G007082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge8 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (-22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P05AtanH1 = N3.frac (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b245ca00483633bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P05AtanH2 = N3.frac (2732947100528428509271521524500606290822147749512603063503051009500349091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbaa473f996236a0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22364772186019155025 : Int) * (2732947100528428509271521524500606290822147749512603063503051009500349091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-12224347859951978699295893454871457167941128857419563112357406918581821327470087470069366455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH2) = N3.frac (-12224347859951978699295893454871457167941128857419563112357406918581821327470087470069366455) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-12224347859951978699295893454871457167941128857419563112357406918581821327470087470069366455 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH2)) = N3.frac (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH2)) = q11EdgeS000G007082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P05AtanDown ^ 2) 1 4 q11EdgeS000G007082P05AtanH2 q11EdgeS000G007082P05AtanH1 q11EdgeS000G007082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6bd59ca371822e15 : q11EdgeS000G007082P05AtanH0 = N3.frac (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanH0_exact : hsum (-q11EdgeS000G007082P05AtanDown ^ 2) 0 6 = q11EdgeS000G007082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge8 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (-22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P05AtanH0 = N3.frac (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6bd59ca371822e15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P05AtanH1 = N3.frac (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b245ca00483633bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22364772186019155025 : Int) * (275329854501319863330033970917463955815836938706179851562873474851414429705083225813927387152713 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-6157689471931819329939084235725114164651336200097609222503801663305267050709913226184842051434195861289712896332825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH1) = N3.frac (-6157689471931819329939084235725114164651336200097609222503801663305267050709913226184842051434195861289712896332825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-6157689471931819329939084235725114164651336200097609222503801663305267050709913226184842051434195861289712896332825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH1)) = N3.frac (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P05AtanDown ^ 2)) * q11EdgeS000G007082P05AtanH1)) = q11EdgeS000G007082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P05AtanDown ^ 2) 0 5 q11EdgeS000G007082P05AtanH1 q11EdgeS000G007082P05AtanH0 q11EdgeS000G007082P05AtanH1_exact hBridge33
theorem q11EdgeS000G007082P05AtanP0_exact : (q11EdgeS000G007082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c51900a08c96be0c : q11EdgeS000G007082P05AtanP1 = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanP1_exact : (q11EdgeS000G007082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P05AtanP1 = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c51900a08c96be0c
  have hBridge2 : q11EdgeS000G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge10 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22364772186019155025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05AtanP0 * (q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22364772186019155025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (22364772186019155025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P05AtanP0 * (q11EdgeS000G007082P05AtanDown ^ 2)) = q11EdgeS000G007082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05AtanDown ^ 2) 0 q11EdgeS000G007082P05AtanP0 q11EdgeS000G007082P05AtanP1 q11EdgeS000G007082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a65154254d54723c : q11EdgeS000G007082P05AtanP2 = N3.frac (500183034932536014136684636214982750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanP2_exact : (q11EdgeS000G007082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P05AtanP2 = N3.frac (500183034932536014136684636214982750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a65154254d54723c
  have hBridge2 : q11EdgeS000G007082P05AtanP1 = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c51900a08c96be0c
  have hBridge3 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge10 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22364772186019155025 : Int) * (22364772186019155025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (500183034932536014136684636214982750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05AtanP1 * (q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (500183034932536014136684636214982750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (500183034932536014136684636214982750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (500183034932536014136684636214982750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P05AtanP1 * (q11EdgeS000G007082P05AtanDown ^ 2)) = q11EdgeS000G007082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05AtanDown ^ 2) 1 q11EdgeS000G007082P05AtanP1 q11EdgeS000G007082P05AtanP2 q11EdgeS000G007082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_10388e61311c6dce : q11EdgeS000G007082P05AtanP3 = N3.frac (11186479627577828853946135954938563085271588016212790640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanP3_exact : (q11EdgeS000G007082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P05AtanP3 = N3.frac (11186479627577828853946135954938563085271588016212790640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10388e61311c6dce
  have hBridge2 : q11EdgeS000G007082P05AtanP2 = N3.frac (500183034932536014136684636214982750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a65154254d54723c
  have hBridge3 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge10 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (500183034932536014136684636214982750625 : Int) * (22364772186019155025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11186479627577828853946135954938563085271588016212790640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05AtanP2 * (q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (11186479627577828853946135954938563085271588016212790640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11186479627577828853946135954938563085271588016212790640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11186479627577828853946135954938563085271588016212790640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P05AtanP2 * (q11EdgeS000G007082P05AtanDown ^ 2)) = q11EdgeS000G007082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05AtanDown ^ 2) 2 q11EdgeS000G007082P05AtanP2 q11EdgeS000G007082P05AtanP3 q11EdgeS000G007082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2490eccf4c505ba4 : q11EdgeS000G007082P05AtanP4 = N3.frac (250183068434322542599931041748327584611158604970409191577131378066290937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanP4_exact : (q11EdgeS000G007082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P05AtanP4 = N3.frac (250183068434322542599931041748327584611158604970409191577131378066290937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2490eccf4c505ba4
  have hBridge2 : q11EdgeS000G007082P05AtanP3 = N3.frac (11186479627577828853946135954938563085271588016212790640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10388e61311c6dce
  have hBridge3 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge10 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11186479627577828853946135954938563085271588016212790640625 : Int) * (22364772186019155025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (250183068434322542599931041748327584611158604970409191577131378066290937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05AtanP3 * (q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (250183068434322542599931041748327584611158604970409191577131378066290937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250183068434322542599931041748327584611158604970409191577131378066290937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (250183068434322542599931041748327584611158604970409191577131378066290937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P05AtanP3 * (q11EdgeS000G007082P05AtanDown ^ 2)) = q11EdgeS000G007082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05AtanDown ^ 2) 3 q11EdgeS000G007082P05AtanP3 q11EdgeS000G007082P05AtanP4 q11EdgeS000G007082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a1ac7004fdb7dde : q11EdgeS000G007082P05AtanP5 = N3.frac (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanP5_exact : (q11EdgeS000G007082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P05AtanP5 = N3.frac (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a1ac7004fdb7dde
  have hBridge2 : q11EdgeS000G007082P05AtanP4 = N3.frac (250183068434322542599931041748327584611158604970409191577131378066290937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2490eccf4c505ba4
  have hBridge3 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge10 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250183068434322542599931041748327584611158604970409191577131378066290937890625 : Int) * (22364772186019155025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05AtanP4 * (q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P05AtanP4 * (q11EdgeS000G007082P05AtanDown ^ 2)) = q11EdgeS000G007082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05AtanDown ^ 2) 4 q11EdgeS000G007082P05AtanP4 q11EdgeS000G007082P05AtanP5 q11EdgeS000G007082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a02adcc59f00b448 : q11EdgeS000G007082P05AtanP6 = N3.frac (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanP6_exact : (q11EdgeS000G007082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P05AtanP6 = N3.frac (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a02adcc59f00b448
  have hBridge2 : q11EdgeS000G007082P05AtanP5 = N3.frac (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a1ac7004fdb7dde
  have hBridge3 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4729140745 : Int) * (4729140745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (22364772186019155025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P05AtanDown ^ 2) = (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanDown) := pow_two q11EdgeS000G007082P05AtanDown
  have hBridge10 : (q11EdgeS000G007082P05AtanDown ^ 2) = N3.frac (22364772186019155025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5595287330332863631422174047172566820431166852268185199180146630169723772895247764728818369140625 : Int) * (22364772186019155025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P05AtanP5 * (q11EdgeS000G007082P05AtanDown ^ 2)) = N3.frac (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P05AtanP5 * (q11EdgeS000G007082P05AtanDown ^ 2)) = q11EdgeS000G007082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P05AtanDown ^ 2) 5 q11EdgeS000G007082P05AtanP5 q11EdgeS000G007082P05AtanP6 q11EdgeS000G007082P05AtanP5_exact hBridge19
def q11EdgeS000G007082P05AtanSeries : QI := ⟨((4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Rat) / (1287 * 2 ^ 507)), ((4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS000G007082P05AtanShifted : QI := ⟨((4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Rat) / (1287 * 2 ^ 507)), ((4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS000G007082P05AtanPositive : QI := ⟨((80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853 : Rat) / (122737884521484375 * 2 ^ 507)), ((80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G007082P05AtanValue : QI := ⟨((858825388989 : Rat) / 549755813888), ((429412694495 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e596b6708b846820 : q11EdgeS000G007082P05AtanSeries.lo = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa931990bf76bfea : q11EdgeS000G007082P05AtanSeries.hi = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanSeries_exact : atser q11EdgeS000G007082P05AtanRatio = q11EdgeS000G007082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P05AtanRatio q11EdgeS000G007082P05AtanDown q11EdgeS000G007082P05AtanUp q11EdgeS000G007082P05AtanH0 q11EdgeS000G007082P05AtanP6 q11EdgeS000G007082P05AtanSeries
    q11EdgeS000G007082P05AtanDown_exact q11EdgeS000G007082P05AtanUp_exact q11EdgeS000G007082P05AtanH0_exact q11EdgeS000G007082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P05AtanDown = N3.frac (4729140745) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G007082P05AtanUp = N3.frac (9458281491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082P05AtanH0 = N3.frac (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6bd59ca371822e15
  have hBridge7 : q11EdgeS000G007082P05AtanP6 = N3.frac (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a02adcc59f00b448
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4729140745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4729140745 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (4729140745 : Int) * (249644953570883488469670058990274211954820576681468972478897883207637587877155616520694606148899391304289505233687653351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (1180606121715698350969654372677459334478308088348731804203239632171490212023374680793611997640487648322814192476523028065649886495 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanH0) = N3.frac (1180606121715698350969654372677459334478308088348731804203239632171490212023374680793611997640487648322814192476523028065649886495) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4729140745 : Int) * (125137326458213800534456303015037556897233358641892208867155381752016392383555184713298651688116705356737597900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (591792029273905424028800079010480458027962054126570308851714808089490207128978491983661797051835743617707534504163756103515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanP6) = N3.frac (591792029273905424028800079010480458027962054126570308851714808089490207128978491983661797051835743617707534504163756103515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (591792029273905424028800079010480458027962054126570308851714808089490207128978491983661797051835743617707534504163756103515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (591792029273905424028800079010480458027962054126570308851714808089490207128978491983661797051835743617707534504163756103515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanP6) / (13 : Rat)) = N3.frac (591792029273905424028800079010480458027962054126570308851714808089490207128978491983661797051835743617707534504163756103515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((1180606121715698350969654372677459334478308088348731804203239632171490212023374680793611997640487648322814192476523028065649886495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (591792029273905424028800079010480458027962054126570308851714808089490207128978491983661797051835743617707534504163756103515625 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanH0) - ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanP6) / (13 : Rat))) = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((1180606121715698350969654372677459334478308088348731804203239632171490212023374680793611997640487648322814192476523028065649886495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (591792029273905424028800079010480458027962054126570308851714808089490207128978491983661797051835743617707534504163756103515625 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4638611975845897661124882601574128067355523842744308091355274640219663440732821565490553344382884095448718618909930716618607880781655471203399787218399515 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanH0) + ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanP6) / (13 : Rat))) = N3.frac (4638611975845897661124882601574128067355523842744308091355274640219663440732821565490553344382884095448718618909930716618607880781655471203399787218399515) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9458281491 : Int) * 549755813888 - (4729140745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G007082P05AtanUp - q11EdgeS000G007082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((4638611975845897661124882601574128067355523842744308091355274640219663440732821565490553344382884095448718618909930716618607880781655471203399787218399515 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanH0) + ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P05AtanUp - q11EdgeS000G007082P05AtanDown)) = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P05AtanSeries.lo = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e596b6708b846820
  have hBridge52 : q11EdgeS000G007082P05AtanSeries.hi = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa931990bf76bfea
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanH0) - ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanP6) / (13 : Rat))) = q11EdgeS000G007082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanH0) + ((q11EdgeS000G007082P05AtanDown * q11EdgeS000G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P05AtanUp - q11EdgeS000G007082P05AtanDown)) = q11EdgeS000G007082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d19c8518ca6d9c55 : q11EdgeS000G007082P05AtanShifted.lo = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a608877ded6fe2e : q11EdgeS000G007082P05AtanShifted.hi = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanShifted_exact : atanS q11EdgeS000G007082P05AtanReduced = q11EdgeS000G007082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P05AtanReduced q11EdgeS000G007082P05AtanRatio q11EdgeS000G007082P05AtanIndex q11EdgeS000G007082P05AtanSeries q11EdgeS000G007082P05AtanShifted
    q11EdgeS000G007082P05AtanIndex_exact q11EdgeS000G007082P05AtanRatio_exact q11EdgeS000G007082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P05AtanSeries.lo = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e596b6708b846820
  have hBridge5 : q11EdgeS000G007082P05AtanSeries.hi = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa931990bf76bfea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P05AtanSeries.lo) = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P05AtanSeries.hi) = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P05AtanShifted.lo = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d19c8518ca6d9c55
  have hBridge17 : q11EdgeS000G007082P05AtanShifted.hi = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a608877ded6fe2e
  have hInt18 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P05AtanSeries.lo) = q11EdgeS000G007082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P05AtanSeries.hi) = q11EdgeS000G007082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4a3fefbced7f9904 : q11EdgeS000G007082P05AtanPositive.lo = N3.frac (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a30f5549a92a4ec : q11EdgeS000G007082P05AtanPositive.hi = N3.frac (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P05AtanPositive_exact : atanP q11EdgeS000G007082P05AtanMagnitude = q11EdgeS000G007082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P05AtanMagnitude q11EdgeS000G007082P05AtanReduced q11EdgeS000G007082P05AtanShifted q11EdgeS000G007082P05AtanPositive
    q11EdgeS000G007082P05AtanReduced_exact q11EdgeS000G007082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P05AtanMagnitude = N3.frac (3828415187375616877397) (32933010975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt7 : (1 : Int) * 32933010975000000000 < (3828415187375616877397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3795482176400616877396 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P05AtanShifted.lo = N3.frac (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d19c8518ca6d9c55
  have hBridge24 : q11EdgeS000G007082P05AtanShifted.hi = N3.frac (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a608877ded6fe2e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (4638611976336338381859340853745528901674835980866676964598660610819728749209122032758746502719655818427565563109478722032823008182344136327819223642861851 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853 : Int) * 100000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P05AtanShifted.hi) = N3.frac (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (4638611975845897661124882484399306271122249885041892447280143950683176723671900412851021342663823083910977206144894900355130644475563639378976078722305765 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371 : Int) * 200000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P05AtanShifted.lo) = N3.frac (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P05AtanPositive.lo = N3.frac (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a3fefbced7f9904
  have hBridge46 : q11EdgeS000G007082P05AtanPositive.hi = N3.frac (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a30f5549a92a4ec
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P05AtanShifted.hi) = q11EdgeS000G007082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P05AtanShifted.lo) = q11EdgeS000G007082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P05AtanValue_exact : atanI q11EdgeS000G007082P05AtanArgument = q11EdgeS000G007082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P05AtanArgument q11EdgeS000G007082P05AtanMagnitude q11EdgeS000G007082P05AtanPositive q11EdgeS000G007082P05AtanValue
    q11EdgeS000G007082P05AtanMagnitude_exact q11EdgeS000G007082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P05AtanArgument = N3.frac (3828415187375616877397) (32933010975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt7 : (0 : Int) * 32933010975000000000 ≤ (3828415187375616877397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828415187375616877397 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P05AtanPositive.lo = N3.frac (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a3fefbced7f9904
  have hBridge10 : q11EdgeS000G007082P05AtanPositive.hi = N3.frac (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a30f5549a92a4ec
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1717650777978 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1499143685812319125464601288807546355025875651256470005829787636262679126425193225581237511766771482390363402688813191284721331014005247528874619431655106028751896444928 rfl
  have hInt13 : (80338085701145892080580365082295599020034394243792213168376945105313599317098614404385320078878860081966894810726765784056376295095375707761544242055421457886452531152853 : Int) * 1099511627776 < ((1717650777978 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49927293232673210497423278835913158099354230711749198744963620453821844750196097694032637107659969853708161529832790951645730441136318249292827223921944893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P05AtanPositive.lo) = N3.frac (1717650777978) 1099511627776 := root129_rdn_cert (1717650777978 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1717650777980 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1499143968532158246954225771332296211570792551453317198072787199651508084537594514086916285802141686542727402302975133321123853127528657309204878208703887170034410192895 rfl
  have hInt17 : (80338085701192664152745919581469537462841119763478696683831840161143725472125891306963783504083941551682284087861812223974869061255288692250767265927059848098527348963371 : Int) * 1099511627776 ≤ (1717650777980 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49927292949953371375933654353388408242809313811552351552720620890433015792083696405526958333624599649555797530218629009609327919022794839512496965144896112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G007082P05AtanPositive.hi) = N3.frac (1717650777980) 1099511627776 := root129_rup_cert (1717650777980 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P05AtanValue.lo = N3.frac (858825388989) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G007082P05AtanValue.hi = N3.frac (429412694495) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717650777978 : Int) * 549755813888 = (858825388989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P05AtanPositive.lo) = q11EdgeS000G007082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717650777980 : Int) * 274877906944 = (429412694495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P05AtanPositive.hi) = q11EdgeS000G007082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P05 : EV := ⟨⟨((-943540760131 : Rat) / 1099511627776), ((-943540760129 : Rat) / 1099511627776)⟩, ⟨((234286193803 : Rat) / 549755813888), ((468572387607 : Rat) / 1099511627776)⟩, ⟨((858825388989 : Rat) / 549755813888), ((429412694495 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G007082P05AtU_exact : edge q11EdgeS000G007082P05U q11EdgeS000G007082Y = q11EdgeS000G007082P05 := by
  refine q11Edge082_exact q11EdgeS000G007082P05U q11EdgeS000G007082Y q11EdgeS000G007082P05LogArgument q11EdgeS000G007082P05AtanArgument q11EdgeS000G007082P05LogValue q11EdgeS000G007082P05AtanValue q11EdgeS000G007082P05
    q11EdgeS000G007082P05LogArgument_exact q11EdgeS000G007082P05AtanArgument_exact q11EdgeS000G007082P05LogValue_exact q11EdgeS000G007082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P05U = N3.frac (3828415187375616877397) (2500082727881762702500) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (2500082727881762702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500082727881762702499 rfl
  have hInt18 : (0 : Int) * 2500082727881762702500 ≤ (3828415187375616877397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828415187375616877397 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P05LogValue.lo = N3.frac (234286193803) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G007082P05LogValue.hi = N3.frac (468572387607) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (234286193803 : Int) * (549755813888 : Int) = (234286193803 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.lo) = N3.frac (234286193803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (468572387607 : Int) * (1099511627776 : Int) = (468572387607 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.hi) = N3.frac (468572387607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P05AtanValue.lo = N3.frac (858825388989) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G007082P05AtanValue.hi = N3.frac (429412694495) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((234286193803 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315469620085 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.lo) - (1 : Rat)) = N3.frac (-315469620085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (274887002970793936948993982464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828415187375616877397 : Int) * (-315469620085 : Int) * (274887002970793936948993982464000 : Int) = (-241549736937805988900989122743749 : Int) * 2500082727881762702500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.lo) - (1 : Rat))) = N3.frac (-241549736937805988900989122743749) (274887002970793936948993982464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (858825388989 : Int) * (4295109421418655264828030976 : Int) = (88386581128698066107109375 : Int) * 1000033091152705081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.lo) = N3.frac (88386581128698066107109375) (4295109421418655264828030976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274887002970793936948993982464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274887002970793936948993982464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-241549736937805988900989122743749 : Int) * 4295109421418655264828030976 + (88386581128698066107109375 : Int) * 274887002970793936948993982464000) * (274887002970793936948993982464000 : Int) = (-235892995745569312670134122743749 : Int) * 274887002970793936948993982464000 * 4295109421418655264828030976 := rfl
  have hBridge57 : ((q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.lo)) = N3.frac (-235892995745569312670134122743749) (274887002970793936948993982464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((468572387607 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630939240169 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.hi) - (1 : Rat)) = N3.frac (-630939240169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828415187375616877397 : Int) * (-630939240169 : Int) * (2748870029707939369489939824640000 : Int) = (-2415497369374231473822515610560093 : Int) * 2500082727881762702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2415497369374231473822515610560093) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147554710709327632414015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (429412694495 : Int) * (2147554710709327632414015488 : Int) = (44193290564400490883203125 : Int) * 1000033091152705081 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.hi) = N3.frac (44193290564400490883203125) (2147554710709327632414015488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147554710709327632414015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2415497369374231473822515610560093 : Int) * 2147554710709327632414015488 + (44193290564400490883203125 : Int) * 2748870029707939369489939824640000) * (2748870029707939369489939824640000 : Int) = (-2358929957451798845492015610560093 : Int) * 2748870029707939369489939824640000 * 2147554710709327632414015488 := rfl
  have hBridge77 : ((q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.hi)) = N3.frac (-2358929957451798845492015610560093) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274887002970793936948993982464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-943540760131 : Int) * 274887002970793936948993982464000 ≤ (-235892995745569312670134122743749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27408747647198951606198024011776 rfl
  have hInt80 : (-235892995745569312670134122743749 : Int) * 1099511627776 < ((-943540760131 : Int)+1) * 274887002970793936948993982464000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247478255323594985342795958452223 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.lo))) = N3.frac (-943540760131) 1099511627776 := root129_rdn_cert (-943540760131 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748870029707939369489939824640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-943540760129 : Int)-1) * 2748870029707939369489939824640000 < (-2358929957451798845492015610560093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1807024918247148950654154107256831 rfl
  have hInt84 : (-2358929957451798845492015610560093 : Int) * 1099511627776 ≤ (-943540760129 : Int) * 2748870029707939369489939824640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 941845111460790418835785717383168 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.hi))) = N3.frac (-943540760129) 1099511627776 := root129_rup_cert (-943540760129 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P05.g.lo = N3.frac (-943540760131) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-943540760131 : Int) * 1099511627776 = (-943540760131 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.lo))) = q11EdgeS000G007082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P05.g.hi = N3.frac (-943540760129) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-943540760129 : Int) * 1099511627776 = (-943540760129 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P05AtanValue.hi))) = q11EdgeS000G007082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P05.l.lo = N3.frac (234286193803) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (234286193803 : Int) * 549755813888 = (234286193803 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.lo) = q11EdgeS000G007082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P05.l.hi = N3.frac (468572387607) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (468572387607 : Int) * 1099511627776 = (468572387607 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P05LogValue.hi) = q11EdgeS000G007082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P05.a.lo = N3.frac (858825388989) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858825388989 : Int) * 549755813888 = (858825388989 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G007082P05AtanValue.lo = q11EdgeS000G007082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P05.a.hi = N3.frac (429412694495) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429412694495 : Int) * 274877906944 = (429412694495 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G007082P05AtanValue.hi = q11EdgeS000G007082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P05_exact : edge (q11EdgeS000G007082X - pinnedEdge 5) q11EdgeS000G007082Y = q11EdgeS000G007082P05 := by
  rw [q11EdgeS000G007082P05U_exact]
  exact q11EdgeS000G007082P05AtU_exact

end Li2Lean.P0.Q11Data
end
