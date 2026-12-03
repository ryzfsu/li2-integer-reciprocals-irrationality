/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G017.Coordinates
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
def q11EdgeS002G017082P03U : Rat := ((138831925720503333591 : Rat) / 78563531062302201250)
def q11EdgeS002G017082P03LogArgument : Rat := ((19453967719874212372393079690743828955281 : Rat) / 6172228412977322842426791780595501562500)
def q11EdgeS002G017082P03AtanArgument : Rat := ((138831925720503333591 : Rat) / 13403884534375000000)
theorem q11EdgeS002G017082P03U_exact : q11EdgeS002G017082X - pinnedEdge 3 = q11EdgeS002G017082P03U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (20 : Int) * 314254124249208805000) * (78563531062302201250 : Int) = (138831925720503333591 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 3) = N3.frac (138831925720503333591) (78563531062302201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P03U = N3.frac (138831925720503333591) (78563531062302201250) := rfl
  have hInt9 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138831925720503333591 : Int) * 78563531062302201250 = (138831925720503333591 : Int) * 78563531062302201250 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 3) = q11EdgeS002G017082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P03LogArgument_exact : q11EdgeS002G017082P03U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P03LogArgument := by
  have hBridge1 : q11EdgeS002G017082P03U = N3.frac (138831925720503333591) (78563531062302201250) := rfl
  have hInt2 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138831925720503333591 : Int) * (138831925720503333591 : Int) * (6172228412977322842426791780595501562500 : Int) = (19274303599263355061836439065743828955281 : Int) * 78563531062302201250 * 78563531062302201250 := rfl
  have hBridge6 : (q11EdgeS002G017082P03U * q11EdgeS002G017082P03U) = N3.frac (19274303599263355061836439065743828955281) (6172228412977322842426791780595501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03U ^ 2) = (q11EdgeS002G017082P03U * q11EdgeS002G017082P03U) := pow_two q11EdgeS002G017082P03U
  have hBridge8 : (q11EdgeS002G017082P03U ^ 2) = N3.frac (19274303599263355061836439065743828955281) (6172228412977322842426791780595501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19274303599263355061836439065743828955281 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 6172228412977322842426791780595501562500) * (6172228412977322842426791780595501562500 : Int) = (19453967719874212372393079690743828955281 : Int) * 6172228412977322842426791780595501562500 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P03U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (19453967719874212372393079690743828955281) (6172228412977322842426791780595501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P03LogArgument = N3.frac (19453967719874212372393079690743828955281) (6172228412977322842426791780595501562500) := rfl
  have hInt23 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19453967719874212372393079690743828955281 : Int) * 6172228412977322842426791780595501562500 = (19453967719874212372393079690743828955281 : Int) * 6172228412977322842426791780595501562500 := rfl
  have hBridge26 : ((q11EdgeS002G017082P03U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P03AtanArgument_exact : q11EdgeS002G017082P03U / q11EdgeS002G017082Y = q11EdgeS002G017082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P03U = N3.frac (138831925720503333591) (78563531062302201250) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13403884534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138831925720503333591 : Int) * 62850824849841761 * (13403884534375000000 : Int) = (138831925720503333591 : Int) * 78563531062302201250 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P03U / q11EdgeS002G017082Y) = N3.frac (138831925720503333591) (13403884534375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P03AtanArgument = N3.frac (138831925720503333591) (13403884534375000000) := rfl
  have hInt10 : (13403884534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13403884534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138831925720503333591 : Int) * 13403884534375000000 = (138831925720503333591 : Int) * 13403884534375000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P03U / q11EdgeS002G017082Y) = q11EdgeS002G017082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P03LogK : Int := 2
def q11EdgeS002G017082P03LogDown : Rat := ((866375249067 : Rat) / 1099511627776)
def q11EdgeS002G017082P03LogUp : Rat := ((216593812267 : Rat) / 274877906944)
def q11EdgeS002G017082P03LogY : Rat := ((-233136378709 : Rat) / 1965886876843)
theorem q11EdgeS002G017082P03LogK_exact : logRed q11EdgeS002G017082P03LogArgument = q11EdgeS002G017082P03LogK := by
  have hBridge1 : q11EdgeS002G017082P03LogArgument = N3.frac (19453967719874212372393079690743828955281) (6172228412977322842426791780595501562500) := rfl
  have hInt2 : (6172228412977322842426791780595501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-647933439554569949300373080571512018879 : Int) * 19453967719874212372393079690743828955281 + (2042192118363521112682714760405522081100 : Int) * 6172228412977322842426791780595501562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P03LogArgument.num = (19453967719874212372393079690743828955281 : Int) ∧ q11EdgeS002G017082P03LogArgument.den = (6172228412977322842426791780595501562500 : Nat) := N3.canonical hInt2 (-647933439554569949300373080571512018879) (2042192118363521112682714760405522081100) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19453967719874212372393079690743828955281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19453967719874212372393079690743828955281 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19453967719874212372393079690743828955281 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6172228412977322842426791780595501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6172228412977322842426791780595501562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6172228412977322842426791780595501562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12344456825954645684853583561191003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19453967719874212372393079690743828955281 : Int) * 1 * (12344456825954645684853583561191003125000 : Int) = (19453967719874212372393079690743828955281 : Int) * 6172228412977322842426791780595501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P03LogArgument / pow2z (1 : Int)) = N3.frac (19453967719874212372393079690743828955281) (12344456825954645684853583561191003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12344456825954645684853583561191003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12344456825954645684853583561191003124999 rfl
  have hInt41 : (4 : Int) * 12344456825954645684853583561191003125000 < (19453967719874212372393079690743828955281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8984075855804054377764904827467474365842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19453967719874212372393079690743828955281 : Int) - (Nat.log2 6172228412977322842426791780595501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G017082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G017082P03LogDown_exact : rdn (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK) = q11EdgeS002G017082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogArgument = N3.frac (19453967719874212372393079690743828955281) (6172228412977322842426791780595501562500) := rfl
  have hInt10 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19453967719874212372393079690743828955281 : Int) * 1 * (24688913651909291369707167122382006250000 : Int) = (19453967719874212372393079690743828955281 : Int) * 6172228412977322842426791780595501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK) = N3.frac (19453967719874212372393079690743828955281) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24688913651909291369707167122382006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866375249067 : Int) * 24688913651909291369707167122382006250000 ≤ (19453967719874212372393079690743828955281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14085581014313240778729719685033152735056 rfl
  have hInt18 : (19453967719874212372393079690743828955281 : Int) * 1099511627776 < ((866375249067 : Int)+1) * 24688913651909291369707167122382006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10603332637596050590977447437348853514943 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK)) = N3.frac (866375249067) 1099511627776 := root129_rdn_cert (866375249067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P03LogDown = N3.frac (866375249067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866375249067 : Int) * 1099511627776 = (866375249067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK)) = q11EdgeS002G017082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P03LogUp_exact : rup (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK) = q11EdgeS002G017082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogArgument = N3.frac (19453967719874212372393079690743828955281) (6172228412977322842426791780595501562500) := rfl
  have hInt10 : (6172228412977322842426791780595501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19453967719874212372393079690743828955281 : Int) * 1 * (24688913651909291369707167122382006250000 : Int) = (19453967719874212372393079690743828955281 : Int) * 6172228412977322842426791780595501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK) = N3.frac (19453967719874212372393079690743828955281) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24688913651909291369707167122382006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866375249068 : Int)-1) * 24688913651909291369707167122382006250000 < (19453967719874212372393079690743828955281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14085581014313240778729719685033152735055 rfl
  have hInt18 : (19453967719874212372393079690743828955281 : Int) * 1099511627776 ≤ (866375249068 : Int) * 24688913651909291369707167122382006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10603332637596050590977447437348853514944 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK)) = N3.frac (866375249068) 1099511627776 := root129_rup_cert (866375249068 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P03LogUp = N3.frac (216593812267) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866375249068 : Int) * 274877906944 = (216593812267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P03LogArgument / pow2z q11EdgeS002G017082P03LogK)) = q11EdgeS002G017082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P03LogY_exact : logCoordinate q11EdgeS002G017082P03LogDown = q11EdgeS002G017082P03LogY := by
  have hBridge1 : q11EdgeS002G017082P03LogDown = N3.frac (866375249067) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((866375249067 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-233136378709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P03LogDown - (1 : Rat)) = N3.frac (-233136378709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((866375249067 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1965886876843 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P03LogDown + (1 : Rat)) = N3.frac (1965886876843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-233136378709 : Int) * 1099511627776 * (1965886876843 : Int) = (-233136378709 : Int) * 1099511627776 * (1965886876843 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P03LogDown - (1 : Rat)) / (q11EdgeS002G017082P03LogDown + (1 : Rat))) = N3.frac (-233136378709) (1965886876843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P03LogDown = ((q11EdgeS002G017082P03LogDown - (1 : Rat)) / (q11EdgeS002G017082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P03LogDown = N3.frac (-233136378709) (1965886876843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt23 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-233136378709 : Int) * 1965886876843 = (-233136378709 : Int) * 1965886876843 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P03LogDown = q11EdgeS002G017082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P03LogH0 : Rat := ((3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092 : Rat) / 2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785)
def q11EdgeS002G017082P03LogH1 : Rat := ((259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347 : Rat) / 772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465)
def q11EdgeS002G017082P03LogH2 : Rat := ((40408537915377826193019840952312833166475148422796264444479525392000256206432 : Rat) / 200011229912242867053923531920213521546342116941829649976114239645299044660785)
def q11EdgeS002G017082P03LogH3 : Rat := ((1495023785901812087630780611214393570123081882715455 : Rat) / 10350642980157230907574783250768667160243945951936293)
def q11EdgeS002G017082P03LogH4 : Rat := ((43000996477676687562673268 : Rat) / 382606410041808940315018251)
def q11EdgeS002G017082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P03LogP1 : Rat := ((54352571077546268506681 : Rat) / 3864711212543524649646649)
def q11EdgeS002G017082P03LogP2 : Rat := ((2954201982739719135602309813012265489741635761 : Rat) / 14935992756359640559270971501830688542920556929201)
def q11EdgeS002G017082P03LogP3 : Rat := ((160568473244288699014386821026434573427024994677415359088671697019241 : Rat) / 57723298675971967403729735041908664226938561887973924957031526593159897449)
def q11EdgeS002G017082P03LogP4 : Rat := ((8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121 : Rat) / 223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401)
def q11EdgeS002G017082P03LogP5 : Rat := ((474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401 : Rat) / 862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249)
def q11EdgeS002G017082P03LogP6 : Rat := ((25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081 : Rat) / 3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601)
theorem q11EdgeS002G017082P03LogH6_exact : hsum (q11EdgeS002G017082P03LogY ^ 2) 6 0 = q11EdgeS002G017082P03LogH6 := by
  have hBridge1 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt2 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge6 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge8 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P03LogH5_exact : hsum (q11EdgeS002G017082P03LogY ^ 2) 5 1 = q11EdgeS002G017082P03LogH5 := by
  have hBridge1 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt2 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge6 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge8 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54352571077546268506681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3864711212543524649646649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH6)) = q11EdgeS002G017082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 5 0 q11EdgeS002G017082P03LogH6 q11EdgeS002G017082P03LogH5 q11EdgeS002G017082P03LogH6_exact hBridge32
theorem q11EdgeS002G017082P03LogH4_exact : hsum (q11EdgeS002G017082P03LogY ^ 2) 4 2 = q11EdgeS002G017082P03LogH4 := by
  have hBridge1 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt2 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge6 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge8 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogH4 = N3.frac (43000996477676687562673268) (382606410041808940315018251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42511823337978771146113139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54352571077546268506681 : Int) * (1 : Int) * (42511823337978771146113139 : Int) = (54352571077546268506681 : Int) * 3864711212543524649646649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH5) = N3.frac (54352571077546268506681) (42511823337978771146113139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42511823337978771146113139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382606410041808940315018251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42511823337978771146113139 + (54352571077546268506681 : Int) * 9) * (382606410041808940315018251 : Int) = (43000996477676687562673268 : Int) * 9 * 42511823337978771146113139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH5)) = N3.frac (43000996477676687562673268) (382606410041808940315018251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382606410041808940315018251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382606410041808940315018251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43000996477676687562673268 : Int) * 382606410041808940315018251 = (43000996477676687562673268 : Int) * 382606410041808940315018251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH5)) = q11EdgeS002G017082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 4 1 q11EdgeS002G017082P03LogH5 q11EdgeS002G017082P03LogH4 q11EdgeS002G017082P03LogH5_exact hBridge32
theorem q11EdgeS002G017082P03LogH3_exact : hsum (q11EdgeS002G017082P03LogY ^ 2) 3 3 = q11EdgeS002G017082P03LogH3 := by
  have hBridge1 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt2 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge6 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge8 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogH3 = N3.frac (1495023785901812087630780611214393570123081882715455) (10350642980157230907574783250768667160243945951936293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P03LogH4 = N3.frac (43000996477676687562673268) (382606410041808940315018251) := rfl
  have hInt19 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382606410041808940315018251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1478663282879604415367826178681238165749135135990899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54352571077546268506681 : Int) * (43000996477676687562673268 : Int) * (1478663282879604415367826178681238165749135135990899 : Int) = (2337214717458238894707776076165057767706678103508 : Int) * 3864711212543524649646649 * 382606410041808940315018251 := rfl
  have hBridge23 : ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH4) = N3.frac (2337214717458238894707776076165057767706678103508) (1478663282879604415367826178681238165749135135990899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1478663282879604415367826178681238165749135135990899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10350642980157230907574783250768667160243945951936293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1478663282879604415367826178681238165749135135990899 + (2337214717458238894707776076165057767706678103508 : Int) * 7) * (10350642980157230907574783250768667160243945951936293 : Int) = (1495023785901812087630780611214393570123081882715455 : Int) * 7 * 1478663282879604415367826178681238165749135135990899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH4)) = N3.frac (1495023785901812087630780611214393570123081882715455) (10350642980157230907574783250768667160243945951936293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10350642980157230907574783250768667160243945951936293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10350642980157230907574783250768667160243945951936293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1495023785901812087630780611214393570123081882715455 : Int) * 10350642980157230907574783250768667160243945951936293 = (1495023785901812087630780611214393570123081882715455 : Int) * 10350642980157230907574783250768667160243945951936293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH4)) = q11EdgeS002G017082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 3 2 q11EdgeS002G017082P03LogH4 q11EdgeS002G017082P03LogH3 q11EdgeS002G017082P03LogH4_exact hBridge32
theorem q11EdgeS002G017082P03LogH2_exact : hsum (q11EdgeS002G017082P03LogY ^ 2) 2 4 = q11EdgeS002G017082P03LogH2 := by
  have hBridge1 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt2 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge6 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge8 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogH2 = N3.frac (40408537915377826193019840952312833166475148422796264444479525392000256206432) (200011229912242867053923531920213521546342116941829649976114239645299044660785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P03LogH3 = N3.frac (1495023785901812087630780611214393570123081882715455) (10350642980157230907574783250768667160243945951936293) := rfl
  have hInt19 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10350642980157230907574783250768667160243945951936293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40002245982448573410784706384042704309268423388365929995222847929059808932157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54352571077546268506681 : Int) * (1495023785901812087630780611214393570123081882715455 : Int) * (40002245982448573410784706384042704309268423388365929995222847929059808932157 : Int) = (81258386585850556447026913654025771441345006886066889851335492588089454855 : Int) * 3864711212543524649646649 * 10350642980157230907574783250768667160243945951936293 := rfl
  have hBridge23 : ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH3) = N3.frac (81258386585850556447026913654025771441345006886066889851335492588089454855) (40002245982448573410784706384042704309268423388365929995222847929059808932157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40002245982448573410784706384042704309268423388365929995222847929059808932157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (200011229912242867053923531920213521546342116941829649976114239645299044660785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40002245982448573410784706384042704309268423388365929995222847929059808932157 + (81258386585850556447026913654025771441345006886066889851335492588089454855 : Int) * 5) * (200011229912242867053923531920213521546342116941829649976114239645299044660785 : Int) = (40408537915377826193019840952312833166475148422796264444479525392000256206432 : Int) * 5 * 40002245982448573410784706384042704309268423388365929995222847929059808932157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH3)) = N3.frac (40408537915377826193019840952312833166475148422796264444479525392000256206432) (200011229912242867053923531920213521546342116941829649976114239645299044660785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200011229912242867053923531920213521546342116941829649976114239645299044660785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200011229912242867053923531920213521546342116941829649976114239645299044660785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40408537915377826193019840952312833166475148422796264444479525392000256206432 : Int) * 200011229912242867053923531920213521546342116941829649976114239645299044660785 = (40408537915377826193019840952312833166475148422796264444479525392000256206432 : Int) * 200011229912242867053923531920213521546342116941829649976114239645299044660785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH3)) = q11EdgeS002G017082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 2 3 q11EdgeS002G017082P03LogH3 q11EdgeS002G017082P03LogH2 q11EdgeS002G017082P03LogH3_exact hBridge32
theorem q11EdgeS002G017082P03LogH1_exact : hsum (q11EdgeS002G017082P03LogY ^ 2) 1 5 = q11EdgeS002G017082P03LogH1 := by
  have hBridge1 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt2 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge6 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge8 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogH1 = N3.frac (259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347) (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P03LogH2 = N3.frac (40408537915377826193019840952312833166475148422796264444479525392000256206432) (200011229912242867053923531920213521546342116941829649976114239645299044660785) := rfl
  have hInt19 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (200011229912242867053923531920213521546342116941829649976114239645299044660785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54352571077546268506681 : Int) * (40408537915377826193019840952312833166475148422796264444479525392000256206432 : Int) * (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) = (2196307929185296621130059240492179548002907538511161078310080071936311219032473265668721010707172192 : Int) * 3864711212543524649646649 * 200011229912242867053923531920213521546342116941829649976114239645299044660785 := rfl
  have hBridge23 : ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH2) = N3.frac (2196307929185296621130059240492179548002907538511161078310080071936311219032473265668721010707172192) (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 + (2196307929185296621130059240492179548002907538511161078310080071936311219032473265668721010707172192 : Int) * 3) * (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) = (259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347 : Int) * 3 * 772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH2)) = N3.frac (259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347) (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347 : Int) * 772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 = (259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347 : Int) * 772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH2)) = q11EdgeS002G017082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 1 4 q11EdgeS002G017082P03LogH2 q11EdgeS002G017082P03LogH1 q11EdgeS002G017082P03LogH2_exact hBridge32
theorem q11EdgeS002G017082P03LogH0_exact : hsum (q11EdgeS002G017082P03LogY ^ 2) 0 6 = q11EdgeS002G017082P03LogH0 := by
  have hBridge1 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt2 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge6 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge8 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P03LogH0 = N3.frac (3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092) (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P03LogH1 = N3.frac (259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347) (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465) := rfl
  have hInt19 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54352571077546268506681 : Int) * (259858188888007235965720342351308338098495875948213791043599990621742868821679763573369212050812825347 : Int) * (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) = (14123960681617857230509806583895176196763957410406314050135362268747529838687481669834885480880510565142863840313548155643307 : Int) * 3864711212543524649646649 * 772985642876465818033770849332448475651478905229107889895869731649419672807941870923101473120316959465 := rfl
  have hBridge23 : ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH1) = N3.frac (14123960681617857230509806583895176196763957410406314050135362268747529838687481669834885480880510565142863840313548155643307) (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 + (14123960681617857230509806583895176196763957410406314050135362268747529838687481669834885480880510565142863840313548155643307 : Int) * 1) * (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) = (3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092 : Int) * 1 * 2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH1)) = N3.frac (3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092) (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092 : Int) * 2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 = (3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092 : Int) * 2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P03LogY ^ 2) * q11EdgeS002G017082P03LogH1)) = q11EdgeS002G017082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 0 5 q11EdgeS002G017082P03LogH1 q11EdgeS002G017082P03LogH0 q11EdgeS002G017082P03LogH1_exact hBridge32
theorem q11EdgeS002G017082P03LogP0_exact : (q11EdgeS002G017082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P03LogP0 := by
  have hBridge1 : q11EdgeS002G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P03LogP1_exact : (q11EdgeS002G017082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P03LogP1 := by
  have hBridge1 : q11EdgeS002G017082P03LogP1 = N3.frac (54352571077546268506681) (3864711212543524649646649) := rfl
  have hBridge2 : q11EdgeS002G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt4 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge8 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge10 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (54352571077546268506681 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1 * 3864711212543524649646649 := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogP0 * (q11EdgeS002G017082P03LogY ^ 2)) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54352571077546268506681 : Int) * 3864711212543524649646649 = (54352571077546268506681 : Int) * 3864711212543524649646649 := rfl
  have hBridge19 : (q11EdgeS002G017082P03LogP0 * (q11EdgeS002G017082P03LogY ^ 2)) = q11EdgeS002G017082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 0 q11EdgeS002G017082P03LogP0 q11EdgeS002G017082P03LogP1 q11EdgeS002G017082P03LogP0_exact hBridge19
theorem q11EdgeS002G017082P03LogP2_exact : (q11EdgeS002G017082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P03LogP2 := by
  have hBridge1 : q11EdgeS002G017082P03LogP2 = N3.frac (2954201982739719135602309813012265489741635761) (14935992756359640559270971501830688542920556929201) := rfl
  have hBridge2 : q11EdgeS002G017082P03LogP1 = N3.frac (54352571077546268506681) (3864711212543524649646649) := rfl
  have hBridge3 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt4 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge8 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge10 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge9.trans hBridge8
  have hInt11 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14935992756359640559270971501830688542920556929201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54352571077546268506681 : Int) * (54352571077546268506681 : Int) * (14935992756359640559270971501830688542920556929201 : Int) = (2954201982739719135602309813012265489741635761 : Int) * 3864711212543524649646649 * 3864711212543524649646649 := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogP1 * (q11EdgeS002G017082P03LogY ^ 2)) = N3.frac (2954201982739719135602309813012265489741635761) (14935992756359640559270971501830688542920556929201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14935992756359640559270971501830688542920556929201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14935992756359640559270971501830688542920556929201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2954201982739719135602309813012265489741635761 : Int) * 14935992756359640559270971501830688542920556929201 = (2954201982739719135602309813012265489741635761 : Int) * 14935992756359640559270971501830688542920556929201 := rfl
  have hBridge19 : (q11EdgeS002G017082P03LogP1 * (q11EdgeS002G017082P03LogY ^ 2)) = q11EdgeS002G017082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 1 q11EdgeS002G017082P03LogP1 q11EdgeS002G017082P03LogP2 q11EdgeS002G017082P03LogP1_exact hBridge19
theorem q11EdgeS002G017082P03LogP3_exact : (q11EdgeS002G017082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P03LogP3 := by
  have hBridge1 : q11EdgeS002G017082P03LogP3 = N3.frac (160568473244288699014386821026434573427024994677415359088671697019241) (57723298675971967403729735041908664226938561887973924957031526593159897449) := rfl
  have hBridge2 : q11EdgeS002G017082P03LogP2 = N3.frac (2954201982739719135602309813012265489741635761) (14935992756359640559270971501830688542920556929201) := rfl
  have hBridge3 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt4 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge8 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge10 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge9.trans hBridge8
  have hInt11 : (14935992756359640559270971501830688542920556929201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57723298675971967403729735041908664226938561887973924957031526593159897449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2954201982739719135602309813012265489741635761 : Int) * (54352571077546268506681 : Int) * (57723298675971967403729735041908664226938561887973924957031526593159897449 : Int) = (160568473244288699014386821026434573427024994677415359088671697019241 : Int) * 14935992756359640559270971501830688542920556929201 * 3864711212543524649646649 := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogP2 * (q11EdgeS002G017082P03LogY ^ 2)) = N3.frac (160568473244288699014386821026434573427024994677415359088671697019241) (57723298675971967403729735041908664226938561887973924957031526593159897449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57723298675971967403729735041908664226938561887973924957031526593159897449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57723298675971967403729735041908664226938561887973924957031526593159897449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160568473244288699014386821026434573427024994677415359088671697019241 : Int) * 57723298675971967403729735041908664226938561887973924957031526593159897449 = (160568473244288699014386821026434573427024994677415359088671697019241 : Int) * 57723298675971967403729735041908664226938561887973924957031526593159897449 := rfl
  have hBridge19 : (q11EdgeS002G017082P03LogP2 * (q11EdgeS002G017082P03LogY ^ 2)) = q11EdgeS002G017082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 2 q11EdgeS002G017082P03LogP2 q11EdgeS002G017082P03LogP3 q11EdgeS002G017082P03LogP2_exact hBridge19
theorem q11EdgeS002G017082P03LogP4_exact : (q11EdgeS002G017082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P03LogP4 := by
  have hBridge1 : q11EdgeS002G017082P03LogP4 = N3.frac (8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121) (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401) := rfl
  have hBridge2 : q11EdgeS002G017082P03LogP3 = N3.frac (160568473244288699014386821026434573427024994677415359088671697019241) (57723298675971967403729735041908664226938561887973924957031526593159897449) := rfl
  have hBridge3 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt4 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge8 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge10 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge9.trans hBridge8
  have hInt11 : (57723298675971967403729735041908664226938561887973924957031526593159897449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160568473244288699014386821026434573427024994677415359088671697019241 : Int) * (54352571077546268506681 : Int) * (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 : Int) = (8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121 : Int) * 57723298675971967403729735041908664226938561887973924957031526593159897449 * 3864711212543524649646649 := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogP3 * (q11EdgeS002G017082P03LogY ^ 2)) = N3.frac (8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121) (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121 : Int) * 223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 = (8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121 : Int) * 223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 := rfl
  have hBridge19 : (q11EdgeS002G017082P03LogP3 * (q11EdgeS002G017082P03LogY ^ 2)) = q11EdgeS002G017082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 3 q11EdgeS002G017082P03LogP3 q11EdgeS002G017082P03LogP4 q11EdgeS002G017082P03LogP3_exact hBridge19
theorem q11EdgeS002G017082P03LogP5_exact : (q11EdgeS002G017082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P03LogP5 := by
  have hBridge1 : q11EdgeS002G017082P03LogP5 = N3.frac (474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401) (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249) := rfl
  have hBridge2 : q11EdgeS002G017082P03LogP4 = N3.frac (8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121) (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401) := rfl
  have hBridge3 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt4 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge8 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge10 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge9.trans hBridge8
  have hInt11 : (223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8727309354823287797586525226333996613339548721911495179889400019282647558087127859994049121 : Int) * (54352571077546268506681 : Int) * (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 : Int) = (474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401 : Int) * 223083879618027653112199379316723946796963609012729549753497758051780569352941376889783974926498401 * 3864711212543524649646649 := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogP4 * (q11EdgeS002G017082P03LogY ^ 2)) = N3.frac (474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401) (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401 : Int) * 862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 = (474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401 : Int) * 862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 := rfl
  have hBridge19 : (q11EdgeS002G017082P03LogP4 * (q11EdgeS002G017082P03LogY ^ 2)) = q11EdgeS002G017082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 4 q11EdgeS002G017082P03LogP4 q11EdgeS002G017082P03LogP5 q11EdgeS002G017082P03LogP4_exact hBridge19
theorem q11EdgeS002G017082P03LogP6_exact : (q11EdgeS002G017082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P03LogP6 := by
  have hBridge1 : q11EdgeS002G017082P03LogP6 = N3.frac (25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081) (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601) := rfl
  have hBridge2 : q11EdgeS002G017082P03LogP5 = N3.frac (474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401) (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249) := rfl
  have hBridge3 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hInt4 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge8 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge10 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge9.trans hBridge8
  have hInt11 : (862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474351702023767217041750840411602343599292316108910555712998550162711383964945687655525746187149133771875230677401 : Int) * (54352571077546268506681 : Int) * (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 : Int) = (25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081 : Int) * 862154770897501335819967337126003825413607606755974684982781407625750099027986653973669288539471981326923773804831513508249 * 3864711212543524649646649 := rfl
  have hBridge15 : (q11EdgeS002G017082P03LogP5 * (q11EdgeS002G017082P03LogY ^ 2)) = N3.frac (25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081) (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081 : Int) * 3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 = (25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081 : Int) * 3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 := rfl
  have hBridge19 : (q11EdgeS002G017082P03LogP5 * (q11EdgeS002G017082P03LogY ^ 2)) = q11EdgeS002G017082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03LogY ^ 2) 5 q11EdgeS002G017082P03LogP5 q11EdgeS002G017082P03LogP6 q11EdgeS002G017082P03LogP5_exact hBridge19
def q11EdgeS002G017082P03LogPositive : QI := ⟨((315557391689 : Rat) / 274877906944), ((1262229566763 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P03LogPositive_exact : logPos q11EdgeS002G017082P03LogArgument q11EdgeS002G017082P03LogK = q11EdgeS002G017082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P03LogArgument q11EdgeS002G017082P03LogK q11EdgeS002G017082P03LogDown q11EdgeS002G017082P03LogUp q11EdgeS002G017082P03LogY q11EdgeS002G017082P03LogH0 q11EdgeS002G017082P03LogP6 q11EdgeS002G017082P03LogPositive
    q11EdgeS002G017082P03LogDown_exact q11EdgeS002G017082P03LogUp_exact q11EdgeS002G017082P03LogY_exact q11EdgeS002G017082P03LogH0_exact q11EdgeS002G017082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P03LogDown = N3.frac (866375249067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P03LogUp = N3.frac (216593812267) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G017082P03LogY = N3.frac (-233136378709) (1965886876843) := rfl
  have hBridge7 : q11EdgeS002G017082P03LogH0 = N3.frac (3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092) (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785) := rfl
  have hBridge8 : q11EdgeS002G017082P03LogP6 = N3.frac (25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081) (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (866375249067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866375249066 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1965886876843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965886876842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-233136378709 : Int) * 1 < (0 : Int) * 1965886876843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233136378708 rfl
  have hBridge16 : q11EdgeS002G017082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082P03LogY) = N3.frac (233136378709) (1965886876843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-233136378709) (1965886876843))
  have hInt18 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-233136378709 : Int) * (3001490241841459985846696629725498431254914314819858597515472939691971622970661237688598970270150925862933740074054742461726092 : Int) * (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 : Int) = (-699756565713318612797825245484317748982831105817187805104196905755269014099769441905915873344529338290567903051678596143754437122338575228 : Int) * 1965886876843 * 2987366281159842128616186823141603255058150357409452283465337577423224093131973756018764084789270415297790876233741194306082785 := rfl
  have hBridge22 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0) = N3.frac (-699756565713318612797825245484317748982831105817187805104196905755269014099769441905915873344529338290567903051678596143754437122338575228) (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-699756565713318612797825245484317748982831105817187805104196905755269014099769441905915873344529338290567903051678596143754437122338575228 : Int) * (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 : Int) = (-1399513131426637225595650490968635497965662211634375610208393811510538028199538883811831746689058676581135806103357192287508874244677150456 : Int) * 1 * 5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) = N3.frac (-1399513131426637225595650490968635497965662211634375610208393811510538028199538883811831746689058676581135806103357192287508874244677150456) (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6550294202922430711230537795757373251213310056386756844030965679075223977817813694156158460273739852557787481933216457062214326643041287994184995323225168983643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233136378709 : Int) * (25782234600001855803470362233219460761961634377833898324595534480343857983209850982030134301087339742642431765827413697310073244324216081 : Int) * (6550294202922430711230537795757373251213310056386756844030965679075223977817813694156158460273739852557787481933216457062214326643041287994184995323225168983643 : Int) = (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429 : Int) * 1965886876843 * 3331979210035467085121656330239328056240381811764083915026778447605674817316512683794089415262632067894932449153696065686359739078618289708196707601 := rfl
  have hBridge32 : ((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) = N3.frac (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429) (6550294202922430711230537795757373251213310056386756844030965679075223977817813694156158460273739852557787481933216457062214326643041287994184995323225168983643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1965886876843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-233136378709 : Int) * (-233136378709 : Int) * (3864711212543524649646649 : Int) = (54352571077546268506681 : Int) * 1965886876843 * 1965886876843 := rfl
  have hBridge37 : (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) = N3.frac (54352571077546268506681) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082P03LogY ^ 2) = (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogY) := pow_two q11EdgeS002G017082P03LogY
  have hBridge39 : (q11EdgeS002G017082P03LogY ^ 2) = N3.frac (54352571077546268506681) (3864711212543524649646649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3864711212543524649646649 - (54352571077546268506681 : Int) * 1) * (3864711212543524649646649 : Int) = (3810358641465978381139968 : Int) * 1 * 3864711212543524649646649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2)) = N3.frac (3810358641465978381139968) (3864711212543524649646649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6550294202922430711230537795757373251213310056386756844030965679075223977817813694156158460273739852557787481933216457062214326643041287994184995323225168983643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3864711212543524649646649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6458172098148432384066443915446223212989056072446381529657571055897741030931898164391331718408199555073305958063237411005808712694496837187407543332522191486976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3810358641465978381139968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429 : Int) * 3864711212543524649646649 * (6458172098148432384066443915446223212989056072446381529657571055897741030931898164391331718408199555073305958063237411005808712694496837187407543332522191486976 : Int) = (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429 : Int) * 6550294202922430711230537795757373251213310056386756844030965679075223977817813694156158460273739852557787481933216457062214326643041287994184995323225168983643 * (3810358641465978381139968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))) = N3.frac (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429) (6458172098148432384066443915446223212989056072446381529657571055897741030931898164391331718408199555073305958063237411005808712694496837187407543332522191486976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6458172098148432384066443915446223212989056072446381529657571055897741030931898164391331718408199555073305958063237411005808712694496837187407543332522191486976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429 : Int) * (3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 : Int) = (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429 : Int) * 1 * 6458172098148432384066443915446223212989056072446381529657571055897741030931898164391331718408199555073305958063237411005808712694496837187407543332522191486976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2)))) = N3.frac (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429) (3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G017082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G017082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G017082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((216593812267 : Int) * 1099511627776 - (866375249067 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G017082P03LogUp - q11EdgeS002G017082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866375249067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (866375249067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (866375249067 : Int) = (1 : Int) * 1099511627776 * (866375249067 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082P03LogUp - q11EdgeS002G017082P03LogDown) / q11EdgeS002G017082P03LogDown) = N3.frac (1) (866375249067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (414399376297857744644263484574465989500131097981976148153027476086771716151463465548443785264526138117203798975724400539539392397896880386191984030503507287080960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1399513131426637225595650490968635497965662211634375610208393811510538028199538883811831746689058676581135806103357192287508874244677150456 : Int) * 3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 - (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429 : Int) * 5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755) * (414399376297857744644263484574465989500131097981976148153027476086771716151463465548443785264526138117203798975724400539539392397896880386191984030503507287080960 : Int) = (-98752721374412099199592225876240462016325840412924636938415127434096304281638344636899750880185555578246176079158397506574185026712582573765422759407100748142007 : Int) * 5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 * 3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) = N3.frac (-98752721374412099199592225876240462016325840412924636938415127434096304281638344636899750880185555578246176079158397506574185026712582573765422759407100748142007) (414399376297857744644263484574465989500131097981976148153027476086771716151463465548443785264526138117203798975724400539539392397896880386191984030503507287080960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (414399376297857744644263484574465989500131097981976148153027476086771716151463465548443785264526138117203798975724400539539392397896880386191984030503507287080960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (39520204191003584350992535073706244421017751501271834197333095177342578520914408259243372465565313159675960443088951162294329871930778540248106387186384896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-98752721374412099199592225876240462016325840412924636938415127434096304281638344636899750880185555578246176079158397506574185026712582573765422759407100748142007 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 414399376297857744644263484574465989500131097981976148153027476086771716151463465548443785264526138117203798975724400539539392397896880386191984030503507287080960) * (39520204191003584350992535073706244421017751501271834197333095177342578520914408259243372465565313159675960443088951162294329871930778540248106387186384896000000000000000000000 : Int) = (45368842815295004487009238309998752800729088794372963003522342369399242663581493118392256614386280789543729459314883607138630477521628590107749854574260451203160001728260496889 : Int) * 414399376297857744644263484574465989500131097981976148153027476086771716151463465548443785264526138117203798975724400539539392397896880386191984030503507287080960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) + ((q11EdgeS002G017082P03LogK : Rat) * L2.lo)) = N3.frac (45368842815295004487009238309998752800729088794372963003522342369399242663581493118392256614386280789543729459314883607138630477521628590107749854574260451203160001728260496889) (39520204191003584350992535073706244421017751501271834197333095177342578520914408259243372465565313159675960443088951162294329871930778540248106387186384896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1399513131426637225595650490968635497965662211634375610208393811510538028199538883811831746689058676581135806103357192287508874244677150456 : Int) * 3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 + (6010776809670315786700675846061263184509453294039277314900705135859713191315724781966032944068429068726032568530631524470095130489298725039563819429 : Int) * 5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755) * (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 : Int) = (-296258164118607999455330534472961865647510348586701631778835138769815369890303054753386144558442821367805837854556147441953968806295774470819508259940838103465691 : Int) * 5872824168455409473896212631201656420626069948479972353708907219327229720062926853443968200351196058526351675476489830931937900801057447755 * 3229086049074216192033221957723111606494528036223190764828785527948870515465949082195665859204099777536652979031618705502904356347248418593703771666261095743488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) = N3.frac (-296258164118607999455330534472961865647510348586701631778835138769815369890303054753386144558442821367805837854556147441953968806295774470819508259940838103465691) (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866375249067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-296258164118607999455330534472961865647510348586701631778835138769815369890303054753386144558442821367805837854556147441953968806295774470819508259940838103465691 : Int) * 866375249067 + (1 : Int) * 1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880) * (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 : Int) = (-296258164117173057575085947605780479751729471871601620243262949689912712421949134709584572667380377086122076771627519820955350976423177564958192906891240741945051 : Int) * 1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 * 866375249067 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) + ((q11EdgeS002G017082P03LogUp - q11EdgeS002G017082P03LogDown) / q11EdgeS002G017082P03LogDown)) = N3.frac (-296258164117173057575085947605780479751729471871601620243262949689912712421949134709584572667380377086122076771627519820955350976423177564958192906891240741945051) (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (118560612573010753052977605221118733263053254503815502591999285532027735562743224777730117396695939479027881329266853486882989615792335620744319161559154688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-296258164117173057575085947605780479751729471871601620243262949689912712421949134709584572667380377086122076771627519820955350976423177564958192906891240741945051 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880) * (118560612573010753052977605221118733263053254503815502591999285532027735562743224777730117396695939479027881329266853486882989615792335620744319161559154688000000000000000000000 : Int) = (136106528446463249089744863356121599127620008528144055189173367440254541928111352529618613855427392329903152849517033703292877640295075719318392665006564578172899528822841206293 : Int) * 1243198128893573233932790453723397968500393293945928444459082428260315148454390396645331355793578414351611396927173201618618177193690641158575952091510521861242880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) + ((q11EdgeS002G017082P03LogUp - q11EdgeS002G017082P03LogDown) / q11EdgeS002G017082P03LogDown)) + ((q11EdgeS002G017082P03LogK : Rat) * L2.hi)) = N3.frac (136106528446463249089744863356121599127620008528144055189173367440254541928111352529618613855427392329903152849517033703292877640295075719318392665006564578172899528822841206293) (118560612573010753052977605221118733263053254503815502591999285532027735562743224777730117396695939479027881329266853486882989615792335620744319161559154688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39520204191003584350992535073706244421017751501271834197333095177342578520914408259243372465565313159675960443088951162294329871930778540248106387186384896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1262229566756 : Int) * 39520204191003584350992535073706244421017751501271834197333095177342578520914408259243372465565313159675960443088951162294329871930778540248106387186384896000000000000000000000 ≤ (45368842815295004487009238309998752800729088794372963003522342369399242663581493118392256614386280789543729459314883607138630477521628590107749854574260451203160001728260496889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39383144956342475502260565706400841858642039361858943844898118410408630609142194582917571994571458716711420675759452828634467276722499987905391073824553799214672155382973988864 rfl
  have hInt115 : (45368842815295004487009238309998752800729088794372963003522342369399242663581493118392256614386280789543729459314883607138630477521628590107749854574260451203160001728260496889 : Int) * 1099511627776 < ((1262229566756 : Int)+1) * 39520204191003584350992535073706244421017751501271834197333095177342578520914408259243372465565313159675960443088951162294329871930778540248106387186384896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137059234661108848731969367305402562375712139412890352434976766933947911772213676325800470993854442964539767329498333659862595208278552342715313361831096785327844617026011135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) + ((q11EdgeS002G017082P03LogK : Rat) * L2.lo))) = N3.frac (1262229566756) 1099511627776 := root129_rdn_cert (1262229566756 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (118560612573010753052977605221118733263053254503815502591999285532027735562743224777730117396695939479027881329266853486882989615792335620744319161559154688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1262229566763 : Int)-1) * 118560612573010753052977605221118733263053254503815502591999285532027735562743224777730117396695939479027881329266853486882989615792335620744319161559154688000000000000000000000 < (136106528446463249089744863356121599127620008528144055189173367440254541928111352529618613855427392329903152849517033703292877640295075719318392665006564578172899528822841206293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42562556799833544882985931415669123881504916587042621596726488425673913780867545258844293972858154847757354711360273019127889172737693049839586803366280649705563860383844794367 rfl
  have hInt119 : (136106528446463249089744863356121599127620008528144055189173367440254541928111352529618613855427392329903152849517033703292877640295075719318392665006564578172899528822841206293 : Int) * 1099511627776 ≤ (1262229566763 : Int) * 118560612573010753052977605221118733263053254503815502591999285532027735562743224777730117396695939479027881329266853486882989615792335620744319161559154688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75998055773177208169991673805449609381548337916772880995272797106353821781875679518885823423837784631270526617906580467755100443054642570904732358192874038294436139616155205632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) + ((q11EdgeS002G017082P03LogUp - q11EdgeS002G017082P03LogDown) / q11EdgeS002G017082P03LogDown)) + ((q11EdgeS002G017082P03LogK : Rat) * L2.hi))) = N3.frac (1262229566763) 1099511627776 := root129_rup_cert (1262229566763 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082P03LogPositive.lo = N3.frac (315557391689) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G017082P03LogPositive.hi = N3.frac (1262229566763) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1262229566756 : Int) * 274877906944 = (315557391689 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) + ((q11EdgeS002G017082P03LogK : Rat) * L2.lo))) = q11EdgeS002G017082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1262229566763 : Int) * 1099511627776 = (1262229566763 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082P03LogY * q11EdgeS002G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P03LogY) * q11EdgeS002G017082P03LogP6) / ((1 : Rat) - (q11EdgeS002G017082P03LogY ^ 2))))) + ((q11EdgeS002G017082P03LogUp - q11EdgeS002G017082P03LogDown) / q11EdgeS002G017082P03LogDown)) + ((q11EdgeS002G017082P03LogK : Rat) * L2.hi))) = q11EdgeS002G017082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082P03LogValue : QI := ⟨((315557391689 : Rat) / 274877906944), ((1262229566763 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P03LogValue_exact : logI q11EdgeS002G017082P03LogArgument = q11EdgeS002G017082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P03LogArgument q11EdgeS002G017082P03LogK q11EdgeS002G017082P03LogPositive q11EdgeS002G017082P03LogValue q11EdgeS002G017082P03LogK_exact q11EdgeS002G017082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P03LogArgument = N3.frac (19453967719874212372393079690743828955281) (6172228412977322842426791780595501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6172228412977322842426791780595501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6172228412977322842426791780595501562499 rfl
  have hInt7 : (0 : Int) * 6172228412977322842426791780595501562500 < (19453967719874212372393079690743828955281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19453967719874212372393079690743828955280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P03LogPositive.lo = N3.frac (315557391689) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G017082P03LogPositive.hi = N3.frac (1262229566763) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G017082P03LogValue.lo = N3.frac (315557391689) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G017082P03LogValue.hi = N3.frac (1262229566763) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315557391689 : Int) * 274877906944 = (315557391689 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G017082P03LogPositive.lo = q11EdgeS002G017082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1262229566763 : Int) * 1099511627776 = (1262229566763 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G017082P03LogPositive.hi = q11EdgeS002G017082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P03AtanMagnitude : Rat := ((138831925720503333591 : Rat) / 13403884534375000000)
def q11EdgeS002G017082P03AtanReduced : Rat := ((13403884534375000000 : Rat) / 138831925720503333591)
def q11EdgeS002G017082P03AtanRatio : Rat := ((13403884534375000000 : Rat) / 138831925720503333591)
def q11EdgeS002G017082P03AtanDown : Rat := ((6634698227 : Rat) / 68719476736)
def q11EdgeS002G017082P03AtanUp : Rat := ((106155171633 : Rat) / 1099511627776)
def q11EdgeS002G017082P03AtanIndex : Nat := 0
theorem q11EdgeS002G017082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P03AtanArgument = q11EdgeS002G017082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P03AtanArgument = N3.frac (138831925720503333591) (13403884534375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13403884534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13403884534374999999 rfl
  have hInt5 : (0 : Int) * 13403884534375000000 ≤ (138831925720503333591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138831925720503333591 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P03AtanMagnitude = N3.frac (138831925720503333591) (13403884534375000000) := rfl
  have hInt8 : (13403884534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13403884534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138831925720503333591 : Int) * 13403884534375000000 = (138831925720503333591 : Int) * 13403884534375000000 := rfl
  have hBridge11 : q11EdgeS002G017082P03AtanArgument = q11EdgeS002G017082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P03AtanMagnitude = q11EdgeS002G017082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P03AtanMagnitude = N3.frac (138831925720503333591) (13403884534375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13403884534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13403884534374999999 rfl
  have hInt5 : (1 : Int) * 13403884534375000000 < (138831925720503333591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125428041186128333590 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13403884534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13403884534375000000 * (138831925720503333591 : Int) = (13403884534375000000 : Int) * 1 * (138831925720503333591 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P03AtanMagnitude) = N3.frac (13403884534375000000) (138831925720503333591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P03AtanReduced = N3.frac (13403884534375000000) (138831925720503333591) := rfl
  have hInt14 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13403884534375000000 : Int) * 138831925720503333591 = (13403884534375000000 : Int) * 138831925720503333591 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P03AtanMagnitude) = q11EdgeS002G017082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P03AtanIndex_exact : atIdx q11EdgeS002G017082P03AtanReduced = q11EdgeS002G017082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P03AtanReduced = N3.frac (13403884534375000000) (138831925720503333591) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (138831925720503333591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138831925720503333590 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13403884534375000000 : Int) * 8 < (1 : Int) * 138831925720503333591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31600849445503333590 rfl
  have hBridge13 : q11EdgeS002G017082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082P03AtanIndex]
theorem q11EdgeS002G017082P03AtanRatio_exact : (q11EdgeS002G017082P03AtanReduced - (q11EdgeS002G017082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P03AtanReduced * ((q11EdgeS002G017082P03AtanIndex : Rat) / 4)) = q11EdgeS002G017082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P03AtanReduced = N3.frac (13403884534375000000) (138831925720503333591) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13403884534375000000 : Int) * 1 - (0 : Int) * 138831925720503333591) * (138831925720503333591 : Int) = (13403884534375000000 : Int) * 138831925720503333591 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082P03AtanReduced - ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (13403884534375000000) (138831925720503333591) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13403884534375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 138831925720503333591 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082P03AtanReduced * ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P03AtanReduced * ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13403884534375000000 : Int) * 1 * (138831925720503333591 : Int) = (13403884534375000000 : Int) * 138831925720503333591 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P03AtanReduced - ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P03AtanReduced * ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13403884534375000000) (138831925720503333591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P03AtanRatio = N3.frac (13403884534375000000) (138831925720503333591) := rfl
  have hInt35 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (138831925720503333591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13403884534375000000 : Int) * 138831925720503333591 = (13403884534375000000 : Int) * 138831925720503333591 := rfl
  have hBridge38 : ((q11EdgeS002G017082P03AtanReduced - ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P03AtanReduced * ((q11EdgeS002G017082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P03AtanDown_exact : rdn q11EdgeS002G017082P03AtanRatio = q11EdgeS002G017082P03AtanDown := by
  have hBridge1 : q11EdgeS002G017082P03AtanRatio = N3.frac (13403884534375000000) (138831925720503333591) := rfl
  have hInt2 : 0 < (138831925720503333591 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106155171632 : Int) * 138831925720503333591 ≤ (13403884534375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51101438019244109488 rfl
  have hInt4 : (13403884534375000000 : Int) * 1099511627776 < ((106155171632 : Int)+1) * 138831925720503333591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87730487701259224102 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P03AtanRatio) = N3.frac (106155171632) 1099511627776 := root129_rdn_cert (106155171632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106155171632 : Int) * 68719476736 = (6634698227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P03AtanRatio) = q11EdgeS002G017082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P03AtanUp_exact : rup q11EdgeS002G017082P03AtanRatio = q11EdgeS002G017082P03AtanUp := by
  have hBridge1 : q11EdgeS002G017082P03AtanRatio = N3.frac (13403884534375000000) (138831925720503333591) := rfl
  have hInt2 : 0 < (138831925720503333591 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106155171633 : Int)-1) * 138831925720503333591 < (13403884534375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51101438019244109487 rfl
  have hInt4 : (13403884534375000000 : Int) * 1099511627776 ≤ (106155171633 : Int) * 138831925720503333591 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87730487701259224103 rfl
  have hBridge5 : (rup q11EdgeS002G017082P03AtanRatio) = N3.frac (106155171633) 1099511627776 := root129_rup_cert (106155171633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P03AtanUp = N3.frac (106155171633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106155171633 : Int) * 1099511627776 = (106155171633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P03AtanRatio) = q11EdgeS002G017082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P03AtanH0 : Rat := ((8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G017082P03AtanH1 : Rat := ((571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G017082P03AtanH2 : Rat := ((72498991793391650846190275685797706096764823516436280081418043840093 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G017082P03AtanH3 : Rat := ((2191889482568744917335973684702564012553677999 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G017082P03AtanH4 : Rat := ((51549858326495884858895 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G017082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P03AtanP1 : Rat := ((44019220563356943529 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G017082P03AtanP2 : Rat := ((1937691779005466788832300582336894973841 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G017082P03AtanP3 : Rat := ((85295681803845141902092883978499220985121180651348169224889 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G017082P03AtanP4 : Rat := ((3754649430425370744555785581882364964760800464436843075130976374323328074293281 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G017082P03AtanP5 : Rat := ((165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G017082P03AtanP6 : Rat := ((7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G017082P03AtanH6_exact : hsum (-q11EdgeS002G017082P03AtanDown ^ 2) 6 0 = q11EdgeS002G017082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge8 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (-44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P03AtanH5_exact : hsum (-q11EdgeS002G017082P03AtanDown ^ 2) 5 1 = q11EdgeS002G017082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge8 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (-44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-44019220563356943529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH6)) = q11EdgeS002G017082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P03AtanDown ^ 2) 5 0 q11EdgeS002G017082P03AtanH6 q11EdgeS002G017082P03AtanH5 q11EdgeS002G017082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1f404444f3ceff3 : q11EdgeS002G017082P03AtanH4 = N3.frac (51549858326495884858895) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanH4_exact : hsum (-q11EdgeS002G017082P03AtanDown ^ 2) 4 2 = q11EdgeS002G017082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge8 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (-44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P03AtanH4 = N3.frac (51549858326495884858895) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a1f404444f3ceff3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-44019220563356943529 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-44019220563356943529 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH5) = N3.frac (-44019220563356943529) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-44019220563356943529 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51549858326495884858895 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH5)) = N3.frac (51549858326495884858895) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51549858326495884858895 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51549858326495884858895 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH5)) = q11EdgeS002G017082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P03AtanDown ^ 2) 4 1 q11EdgeS002G017082P03AtanH5 q11EdgeS002G017082P03AtanH4 q11EdgeS002G017082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b02a6f8b97ad2ca : q11EdgeS002G017082P03AtanH3 = N3.frac (2191889482568744917335973684702564012553677999) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanH3_exact : hsum (-q11EdgeS002G017082P03AtanDown ^ 2) 3 3 = q11EdgeS002G017082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge8 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (-44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P03AtanH3 = N3.frac (2191889482568744917335973684702564012553677999) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4b02a6f8b97ad2ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P03AtanH4 = N3.frac (51549858326495884858895) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a1f404444f3ceff3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-44019220563356943529 : Int) * (51549858326495884858895 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2269184583683824810866060612803396648340455 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH4) = N3.frac (-2269184583683824810866060612803396648340455) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2269184583683824810866060612803396648340455 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2191889482568744917335973684702564012553677999 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH4)) = N3.frac (2191889482568744917335973684702564012553677999) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2191889482568744917335973684702564012553677999 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2191889482568744917335973684702564012553677999 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH4)) = q11EdgeS002G017082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P03AtanDown ^ 2) 3 2 q11EdgeS002G017082P03AtanH4 q11EdgeS002G017082P03AtanH3 q11EdgeS002G017082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54fc2edb45407554 : q11EdgeS002G017082P03AtanH2 = N3.frac (72498991793391650846190275685797706096764823516436280081418043840093) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanH2_exact : hsum (-q11EdgeS002G017082P03AtanDown ^ 2) 2 4 = q11EdgeS002G017082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge8 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (-44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P03AtanH2 = N3.frac (72498991793391650846190275685797706096764823516436280081418043840093) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_54fc2edb45407554
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P03AtanH3 = N3.frac (2191889482568744917335973684702564012553677999) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4b02a6f8b97ad2ca
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-44019220563356943529 : Int) * (2191889482568744917335973684702564012553677999 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-96485266583695907093383499797180700045895519228850803563892718471 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH3) = N3.frac (-96485266583695907093383499797180700045895519228850803563892718471) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-96485266583695907093383499797180700045895519228850803563892718471 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72498991793391650846190275685797706096764823516436280081418043840093 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH3)) = N3.frac (72498991793391650846190275685797706096764823516436280081418043840093) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72498991793391650846190275685797706096764823516436280081418043840093 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72498991793391650846190275685797706096764823516436280081418043840093 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH3)) = q11EdgeS002G017082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P03AtanDown ^ 2) 2 3 q11EdgeS002G017082P03AtanH3 q11EdgeS002G017082P03AtanH2 q11EdgeS002G017082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bfaac6eef9a1f029 : q11EdgeS002G017082P03AtanH1 = N3.frac (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanH1_exact : hsum (-q11EdgeS002G017082P03AtanDown ^ 2) 1 5 = q11EdgeS002G017082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge8 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (-44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P03AtanH1 = N3.frac (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_bfaac6eef9a1f029
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P03AtanH2 = N3.frac (72498991793391650846190275685797706096764823516436280081418043840093) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_54fc2edb45407554
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44019220563356943529 : Int) * (72498991793391650846190275685797706096764823516436280081418043840093 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3191349110374312050420810588411080304481712115504061920228203424920951033324918507108197 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH2) = N3.frac (-3191349110374312050420810588411080304481712115504061920228203424920951033324918507108197) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3191349110374312050420810588411080304481712115504061920228203424920951033324918507108197 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH2)) = N3.frac (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH2)) = q11EdgeS002G017082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P03AtanDown ^ 2) 1 4 q11EdgeS002G017082P03AtanH2 q11EdgeS002G017082P03AtanH1 q11EdgeS002G017082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_45c3f4ac84631632 : q11EdgeS002G017082P03AtanH0 = N3.frac (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanH0_exact : hsum (-q11EdgeS002G017082P03AtanDown ^ 2) 0 6 = q11EdgeS002G017082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge8 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (-44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P03AtanH0 = N3.frac (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_45c3f4ac84631632
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P03AtanH1 = N3.frac (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_bfaac6eef9a1f029
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44019220563356943529 : Int) * (571216988942929259639045686021166990011545142055432551723507689886678268016151130233571483 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-25144526625815427507215488969332313853333644838682281340435063201781959022308573599166613630826914528415783507 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH1) = N3.frac (-25144526625815427507215488969332313853333644838682281340435063201781959022308573599166613630826914528415783507) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-25144526625815427507215488969332313853333644838682281340435063201781959022308573599166613630826914528415783507 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH1)) = N3.frac (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P03AtanDown ^ 2)) * q11EdgeS002G017082P03AtanH1)) = q11EdgeS002G017082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P03AtanDown ^ 2) 0 5 q11EdgeS002G017082P03AtanH1 q11EdgeS002G017082P03AtanH0 q11EdgeS002G017082P03AtanH1_exact hBridge33
theorem q11EdgeS002G017082P03AtanP0_exact : (q11EdgeS002G017082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82bf5682ce945467 : q11EdgeS002G017082P03AtanP1 = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanP1_exact : (q11EdgeS002G017082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P03AtanP1 = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_82bf5682ce945467
  have hBridge2 : q11EdgeS002G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge10 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (44019220563356943529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03AtanP0 * (q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44019220563356943529 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (44019220563356943529 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P03AtanP0 * (q11EdgeS002G017082P03AtanDown ^ 2)) = q11EdgeS002G017082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03AtanDown ^ 2) 0 q11EdgeS002G017082P03AtanP0 q11EdgeS002G017082P03AtanP1 q11EdgeS002G017082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_781e841faca8b73f : q11EdgeS002G017082P03AtanP2 = N3.frac (1937691779005466788832300582336894973841) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanP2_exact : (q11EdgeS002G017082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P03AtanP2 = N3.frac (1937691779005466788832300582336894973841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_781e841faca8b73f
  have hBridge2 : q11EdgeS002G017082P03AtanP1 = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_82bf5682ce945467
  have hBridge3 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge10 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44019220563356943529 : Int) * (44019220563356943529 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1937691779005466788832300582336894973841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03AtanP1 * (q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (1937691779005466788832300582336894973841) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1937691779005466788832300582336894973841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1937691779005466788832300582336894973841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P03AtanP1 * (q11EdgeS002G017082P03AtanDown ^ 2)) = q11EdgeS002G017082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03AtanDown ^ 2) 1 q11EdgeS002G017082P03AtanP1 q11EdgeS002G017082P03AtanP2 q11EdgeS002G017082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_360cc8f86b9c7f06 : q11EdgeS002G017082P03AtanP3 = N3.frac (85295681803845141902092883978499220985121180651348169224889) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanP3_exact : (q11EdgeS002G017082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P03AtanP3 = N3.frac (85295681803845141902092883978499220985121180651348169224889) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_360cc8f86b9c7f06
  have hBridge2 : q11EdgeS002G017082P03AtanP2 = N3.frac (1937691779005466788832300582336894973841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_781e841faca8b73f
  have hBridge3 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge10 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1937691779005466788832300582336894973841 : Int) * (44019220563356943529 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (85295681803845141902092883978499220985121180651348169224889 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03AtanP2 * (q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (85295681803845141902092883978499220985121180651348169224889) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85295681803845141902092883978499220985121180651348169224889 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (85295681803845141902092883978499220985121180651348169224889 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P03AtanP2 * (q11EdgeS002G017082P03AtanDown ^ 2)) = q11EdgeS002G017082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03AtanDown ^ 2) 2 q11EdgeS002G017082P03AtanP2 q11EdgeS002G017082P03AtanP3 q11EdgeS002G017082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f07be8809e29f7e7 : q11EdgeS002G017082P03AtanP4 = N3.frac (3754649430425370744555785581882364964760800464436843075130976374323328074293281) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanP4_exact : (q11EdgeS002G017082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P03AtanP4 = N3.frac (3754649430425370744555785581882364964760800464436843075130976374323328074293281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f07be8809e29f7e7
  have hBridge2 : q11EdgeS002G017082P03AtanP3 = N3.frac (85295681803845141902092883978499220985121180651348169224889) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_360cc8f86b9c7f06
  have hBridge3 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge10 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85295681803845141902092883978499220985121180651348169224889 : Int) * (44019220563356943529 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (3754649430425370744555785581882364964760800464436843075130976374323328074293281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03AtanP3 * (q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (3754649430425370744555785581882364964760800464436843075130976374323328074293281) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3754649430425370744555785581882364964760800464436843075130976374323328074293281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (3754649430425370744555785581882364964760800464436843075130976374323328074293281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P03AtanP3 * (q11EdgeS002G017082P03AtanDown ^ 2)) = q11EdgeS002G017082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03AtanDown ^ 2) 3 q11EdgeS002G017082P03AtanP3 q11EdgeS002G017082P03AtanP4 q11EdgeS002G017082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_39e3a356dcf74c0c : q11EdgeS002G017082P03AtanP5 = N3.frac (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanP5_exact : (q11EdgeS002G017082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P03AtanP5 = N3.frac (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_39e3a356dcf74c0c
  have hBridge2 : q11EdgeS002G017082P03AtanP4 = N3.frac (3754649430425370744555785581882364964760800464436843075130976374323328074293281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f07be8809e29f7e7
  have hBridge3 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge10 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3754649430425370744555785581882364964760800464436843075130976374323328074293281 : Int) * (44019220563356943529 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03AtanP4 * (q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P03AtanP4 * (q11EdgeS002G017082P03AtanDown ^ 2)) = q11EdgeS002G017082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03AtanDown ^ 2) 4 q11EdgeS002G017082P03AtanP4 q11EdgeS002G017082P03AtanP5 q11EdgeS002G017082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a100ee47b06a7e2e : q11EdgeS002G017082P03AtanP6 = N3.frac (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanP6_exact : (q11EdgeS002G017082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P03AtanP6 = N3.frac (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_a100ee47b06a7e2e
  have hBridge2 : q11EdgeS002G017082P03AtanP5 = N3.frac (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_39e3a356dcf74c0c
  have hBridge3 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6634698227 : Int) * (6634698227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (44019220563356943529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P03AtanDown ^ 2) = (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanDown) := pow_two q11EdgeS002G017082P03AtanDown
  have hBridge10 : (q11EdgeS002G017082P03AtanDown ^ 2) = N3.frac (44019220563356943529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165276741415976915533502528791310219746833807993865913666250554899737091222792580397800220901128649 : Int) * (44019220563356943529 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P03AtanP5 * (q11EdgeS002G017082P03AtanDown ^ 2)) = N3.frac (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P03AtanP5 * (q11EdgeS002G017082P03AtanDown ^ 2)) = q11EdgeS002G017082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P03AtanDown ^ 2) 5 q11EdgeS002G017082P03AtanP5 q11EdgeS002G017082P03AtanP6 q11EdgeS002G017082P03AtanP5_exact hBridge19
def q11EdgeS002G017082P03AtanSeries : QI := ⟨((3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Rat) / (45045 * 2 ^ 468)), ((3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G017082P03AtanShifted : QI := ⟨((3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Rat) / (45045 * 2 ^ 468)), ((3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G017082P03AtanPositive : QI := ⟨((965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017 : Rat) / (859165191650390625 * 2 ^ 468)), ((965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G017082P03AtanValue : QI := ⟨((1621281661417 : Rat) / 1099511627776), ((1621281661419 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7d0fb79ac7c68d4a : q11EdgeS002G017082P03AtanSeries.lo = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1184f3686f2ee287 : q11EdgeS002G017082P03AtanSeries.hi = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanSeries_exact : atser q11EdgeS002G017082P03AtanRatio = q11EdgeS002G017082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P03AtanRatio q11EdgeS002G017082P03AtanDown q11EdgeS002G017082P03AtanUp q11EdgeS002G017082P03AtanH0 q11EdgeS002G017082P03AtanP6 q11EdgeS002G017082P03AtanSeries
    q11EdgeS002G017082P03AtanDown_exact q11EdgeS002G017082P03AtanUp_exact q11EdgeS002G017082P03AtanH0_exact q11EdgeS002G017082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P03AtanDown = N3.frac (6634698227) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G017082P03AtanUp = N3.frac (106155171633) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P03AtanH0 = N3.frac (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_45c3f4ac84631632
  have hBridge7 : q11EdgeS002G017082P03AtanP6 = N3.frac (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_a100ee47b06a7e2e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6634698227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6634698227 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6634698227 : Int) * (8112555522685516707129834778905720486003406387128646070660328153157322312999809683002550415772396641477238908333 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (53824357742800655975373193066408720708644378672642903705920595916991070802127376355154453280003232832749791645972370625591 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanH0) = N3.frac (53824357742800655975373193066408720708644378672642903705920595916991070802127376355154453280003232832749791645972370625591) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6634698227 : Int) * (7275353334382799240328307887996005671149069789357376550724038054929508170512278367843936712739111650654637807057062321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (48269773868428096259103171242397213409454678384148649670460150849321336468879826968864620720710392382153368847808659468967204867 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanP6) = N3.frac (48269773868428096259103171242397213409454678384148649670460150849321336468879826968864620720710392382153368847808659468967204867) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48269773868428096259103171242397213409454678384148649670460150849321336468879826968864620720710392382153368847808659468967204867 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (48269773868428096259103171242397213409454678384148649670460150849321336468879826968864620720710392382153368847808659468967204867 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanP6) / (13 : Rat)) = N3.frac (48269773868428096259103171242397213409454678384148649670460150849321336468879826968864620720710392382153368847808659468967204867) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((53824357742800655975373193066408720708644378672642903705920595916991070802127376355154453280003232832749791645972370625591 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (48269773868428096259103171242397213409454678384148649670460150849321336468879826968864620720710392382153368847808659468967204867 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanH0) - ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanP6) / (13 : Rat))) = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((53824357742800655975373193066408720708644378672642903705920595916991070802127376355154453280003232832749791645972370625591 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (48269773868428096259103171242397213409454678384148649670460150849321336468879826968864620720710392382153368847808659468967204867 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3304318458565799420567495872995162446088003832582033521256626044216981546759321934540733072376507531943119099033408062630292216731515350581690523 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanH0) + ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanP6) / (13 : Rat))) = N3.frac (3304318458565799420567495872995162446088003832582033521256626044216981546759321934540733072376507531943119099033408062630292216731515350581690523) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((106155171633 : Int) * 68719476736 - (6634698227 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G017082P03AtanUp - q11EdgeS002G017082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3304318458565799420567495872995162446088003832582033521256626044216981546759321934540733072376507531943119099033408062630292216731515350581690523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanH0) + ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P03AtanUp - q11EdgeS002G017082P03AtanDown)) = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082P03AtanSeries.lo = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d0fb79ac7c68d4a
  have hBridge52 : q11EdgeS002G017082P03AtanSeries.hi = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1184f3686f2ee287
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanH0) - ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanP6) / (13 : Rat))) = q11EdgeS002G017082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanH0) + ((q11EdgeS002G017082P03AtanDown * q11EdgeS002G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P03AtanUp - q11EdgeS002G017082P03AtanDown)) = q11EdgeS002G017082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc29f0d1ae6427af : q11EdgeS002G017082P03AtanShifted.lo = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cfa238bbdc8bc5b : q11EdgeS002G017082P03AtanShifted.hi = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanShifted_exact : atanS q11EdgeS002G017082P03AtanReduced = q11EdgeS002G017082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P03AtanReduced q11EdgeS002G017082P03AtanRatio q11EdgeS002G017082P03AtanIndex q11EdgeS002G017082P03AtanSeries q11EdgeS002G017082P03AtanShifted
    q11EdgeS002G017082P03AtanIndex_exact q11EdgeS002G017082P03AtanRatio_exact q11EdgeS002G017082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P03AtanSeries.lo = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d0fb79ac7c68d4a
  have hBridge5 : q11EdgeS002G017082P03AtanSeries.hi = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1184f3686f2ee287
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082P03AtanSeries.lo) = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082P03AtanSeries.hi) = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082P03AtanShifted.lo = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc29f0d1ae6427af
  have hBridge17 : q11EdgeS002G017082P03AtanShifted.hi = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1cfa238bbdc8bc5b
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082P03AtanSeries.lo) = q11EdgeS002G017082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082P03AtanSeries.hi) = q11EdgeS002G017082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a99d7ae04b746d06 : q11EdgeS002G017082P03AtanPositive.lo = N3.frac (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26943fea4a819888 : q11EdgeS002G017082P03AtanPositive.hi = N3.frac (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P03AtanPositive_exact : atanP q11EdgeS002G017082P03AtanMagnitude = q11EdgeS002G017082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P03AtanMagnitude q11EdgeS002G017082P03AtanReduced q11EdgeS002G017082P03AtanShifted q11EdgeS002G017082P03AtanPositive
    q11EdgeS002G017082P03AtanReduced_exact q11EdgeS002G017082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P03AtanMagnitude = N3.frac (138831925720503333591) (13403884534375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13403884534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13403884534374999999 rfl
  have hInt7 : (1 : Int) * 13403884534375000000 < (138831925720503333591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125428041186128333590 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P03AtanShifted.lo = N3.frac (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc29f0d1ae6427af
  have hBridge24 : q11EdgeS002G017082P03AtanShifted.hi = N3.frac (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1cfa238bbdc8bc5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3304318458597023147160413899332589862819185133937357098271701958624120109936518338743259173923966443723859340857257309404731322704774385816486043 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P03AtanShifted.hi) = N3.frac (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3304318458565464911034587666288086861111294019893106000335423894074765257913936137679003735175613300121524576014199739784176902721395407851962213 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P03AtanShifted.lo) = N3.frac (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P03AtanPositive.lo = N3.frac (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a99d7ae04b746d06
  have hBridge46 : q11EdgeS002G017082P03AtanPositive.hi = N3.frac (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26943fea4a819888
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P03AtanShifted.hi) = q11EdgeS002G017082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P03AtanShifted.lo) = q11EdgeS002G017082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P03AtanValue_exact : atanI q11EdgeS002G017082P03AtanArgument = q11EdgeS002G017082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P03AtanArgument q11EdgeS002G017082P03AtanMagnitude q11EdgeS002G017082P03AtanPositive q11EdgeS002G017082P03AtanValue
    q11EdgeS002G017082P03AtanMagnitude_exact q11EdgeS002G017082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P03AtanArgument = N3.frac (138831925720503333591) (13403884534375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13403884534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13403884534374999999 rfl
  have hInt7 : (0 : Int) * 13403884534375000000 ≤ (138831925720503333591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138831925720503333591 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P03AtanPositive.lo = N3.frac (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a99d7ae04b746d06
  have hBridge10 : q11EdgeS002G017082P03AtanPositive.hi = N3.frac (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26943fea4a819888
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1621281661417 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 622525589700205468504815651127127460955658675808062652128101488913053613021635535514463029726076006911727956327777957007330111292520354051147819506099596296192 rfl
  have hInt13 : (965546709560889947886333898608753555954397292405428641655650979701237226539650684853730629273653559112450785733428012296073541058276624511028635866430657024017 : Int) * 1099511627776 < ((1621281661417 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32283417017706779191070167399175824043536826035142188379493031528784321639724653610102487861953589301962999387307242692991211314698589539252180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P03AtanPositive.lo) = N3.frac (1621281661417) 1099511627776 := root129_rdn_cert (1621281661417 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1621281661419 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 629540766659631167920372496580048440688205271164079413288990047315377325929246236573250794630253201659387576588438932353352982653003825832870464283618725330943 rfl
  have hInt17 : (965546709561491873474893630765536915290637706186709356573389077277083706751530511571697864882559747104932110270431605742621930910387568735477123392247513460719 : Int) * 1099511627776 ≤ (1621281661419 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25268240058281079775513321946254844310990230679125427218604473126460608732113952551314722957776394554303379126646267346968339954215117757529535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G017082P03AtanPositive.hi) = N3.frac (1621281661419) 1099511627776 := root129_rup_cert (1621281661419 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P03AtanValue.lo = N3.frac (1621281661417) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082P03AtanValue.hi = N3.frac (1621281661419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621281661417 : Int) * 1099511627776 = (1621281661417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P03AtanPositive.lo) = q11EdgeS002G017082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621281661419 : Int) * 1099511627776 = (1621281661419 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P03AtanPositive.hi) = q11EdgeS002G017082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P03 : EV := ⟨⟨((-275553829725 : Rat) / 549755813888), ((-551107659443 : Rat) / 1099511627776)⟩, ⟨((315557391689 : Rat) / 549755813888), ((1262229566763 : Rat) / 2199023255552)⟩, ⟨((1621281661417 : Rat) / 1099511627776), ((1621281661419 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082P03AtU_exact : edge q11EdgeS002G017082P03U q11EdgeS002G017082Y = q11EdgeS002G017082P03 := by
  refine q11Edge082_exact q11EdgeS002G017082P03U q11EdgeS002G017082Y q11EdgeS002G017082P03LogArgument q11EdgeS002G017082P03AtanArgument q11EdgeS002G017082P03LogValue q11EdgeS002G017082P03AtanValue q11EdgeS002G017082P03
    q11EdgeS002G017082P03LogArgument_exact q11EdgeS002G017082P03AtanArgument_exact q11EdgeS002G017082P03LogValue_exact q11EdgeS002G017082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P03U = N3.frac (138831925720503333591) (78563531062302201250) := rfl
  have hBridge5 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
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
  have hInt17 : 0 < (78563531062302201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78563531062302201249 rfl
  have hInt18 : (0 : Int) * 78563531062302201250 ≤ (138831925720503333591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138831925720503333591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P03LogValue.lo = N3.frac (315557391689) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G017082P03LogValue.hi = N3.frac (1262229566763) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315557391689 : Int) * (549755813888 : Int) = (315557391689 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.lo) = N3.frac (315557391689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1262229566763 : Int) * (2199023255552 : Int) = (1262229566763 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.hi) = N3.frac (1262229566763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P03AtanValue.lo = N3.frac (1621281661417) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082P03AtanValue.hi = N3.frac (1621281661419) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315557391689 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-234198422199 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.lo) - (1 : Rat)) = N3.frac (-234198422199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138831925720503333591 : Int) * (-234198422199 : Int) * (43190757961071115883207720960000 : Int) = (-32514217954590646991131956786609 : Int) * 78563531062302201250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32514217954590646991131956786609) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1621281661417 : Int) * (2159537898053555794160386048 : Int) = (543286804683328286192734375 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.lo) = N3.frac (543286804683328286192734375) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32514217954590646991131956786609 : Int) * 2159537898053555794160386048 + (543286804683328286192734375 : Int) * 43190757961071115883207720960000) * (43190757961071115883207720960000 : Int) = (-21648481860924081267277269286609 : Int) * 43190757961071115883207720960000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.lo)) = N3.frac (-21648481860924081267277269286609) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1262229566763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936793688789 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.hi) - (1 : Rat)) = N3.frac (-936793688789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78563531062302201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138831925720503333591 : Int) * (-936793688789 : Int) * (172763031844284463532830883840000 : Int) = (-130056871817390764484484303811299 : Int) * 78563531062302201250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.hi) - (1 : Rat))) = N3.frac (-130056871817390764484484303811299) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1621281661419 : Int) * (2159537898053555794160386048 : Int) = (543286804683998480419453125 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.hi) = N3.frac (543286804683998480419453125) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130056871817390764484484303811299 : Int) * 2159537898053555794160386048 + (543286804683998480419453125 : Int) * 172763031844284463532830883840000) * (172763031844284463532830883840000 : Int) = (-86593927442670886050928053811299 : Int) * 172763031844284463532830883840000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.hi)) = N3.frac (-86593927442670886050928053811299) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43190757961071115883207720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-551107659450 : Int) * 43190757961071115883207720960000 ≤ (-21648481860924081267277269286609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13510647652987379590555202748416 rfl
  have hInt80 : (-21648481860924081267277269286609 : Int) * 1099511627776 < ((-551107659450 : Int)+1) * 43190757961071115883207720960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29680110308083736292652518211583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.lo))) = N3.frac (-551107659450) 1099511627776 := root129_rdn_cert (-551107659450 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172763031844284463532830883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-551107659443 : Int)-1) * 172763031844284463532830883840000 < (-86593927442670886050928053811299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144946523611482963015158753918975 rfl
  have hInt84 : (-86593927442670886050928053811299 : Int) * 1099511627776 ≤ (-551107659443 : Int) * 172763031844284463532830883840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27816508232801500517672129921024 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.hi))) = N3.frac (-551107659443) 1099511627776 := root129_rup_cert (-551107659443 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P03.g.lo = N3.frac (-275553829725) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-551107659450 : Int) * 549755813888 = (-275553829725 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.lo))) = q11EdgeS002G017082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P03.g.hi = N3.frac (-551107659443) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-551107659443 : Int) * 1099511627776 = (-551107659443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P03AtanValue.hi))) = q11EdgeS002G017082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P03.l.lo = N3.frac (315557391689) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315557391689 : Int) * 549755813888 = (315557391689 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.lo) = q11EdgeS002G017082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P03.l.hi = N3.frac (1262229566763) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1262229566763 : Int) * 2199023255552 = (1262229566763 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P03LogValue.hi) = q11EdgeS002G017082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P03.a.lo = N3.frac (1621281661417) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1621281661417 : Int) * 1099511627776 = (1621281661417 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082P03AtanValue.lo = q11EdgeS002G017082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P03.a.hi = N3.frac (1621281661419) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1621281661419 : Int) * 1099511627776 = (1621281661419 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082P03AtanValue.hi = q11EdgeS002G017082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P03_exact : edge (q11EdgeS002G017082X - pinnedEdge 3) q11EdgeS002G017082Y = q11EdgeS002G017082P03 := by
  rw [q11EdgeS002G017082P03U_exact]
  exact q11EdgeS002G017082P03AtU_exact

end Li2Lean.P0.Q11Data
end
