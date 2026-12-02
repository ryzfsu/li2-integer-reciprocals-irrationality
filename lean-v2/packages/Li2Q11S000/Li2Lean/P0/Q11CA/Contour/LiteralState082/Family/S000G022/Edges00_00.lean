/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G022.Coordinates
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
def q11EdgeS000G022082P00U : Rat := ((10781403956172130535991 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082P00LogArgument : Rat := ((116277723158189683014315664482212548946352081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082P00AtanArgument : Rat := ((3593801318724043511997 : Rat) / 65871838550000000000)
theorem q11EdgeS000G022082P00U_exact : q11EdgeS000G022082X - pinnedEdge 0 = q11EdgeS000G022082P00U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (8 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (10781403956172130535991 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 0) = N3.frac (10781403956172130535991) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P00U = N3.frac (10781403956172130535991) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781403956172130535991 : Int) * 5001489364887230045000 = (10781403956172130535991 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 0) = q11EdgeS000G022082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P00LogArgument_exact : q11EdgeS000G022082P00U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P00LogArgument := by
  have hBridge1 : q11EdgeS000G022082P00U = N3.frac (10781403956172130535991) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781403956172130535991 : Int) * (10781403956172130535991 : Int) * (25014895867080067763764659912750702025000000 : Int) = (116238671266164067619393164482212548946352081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082P00U * q11EdgeS000G022082P00U) = N3.frac (116238671266164067619393164482212548946352081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00U ^ 2) = (q11EdgeS000G022082P00U * q11EdgeS000G022082P00U) := pow_two q11EdgeS000G022082P00U
  have hBridge8 : (q11EdgeS000G022082P00U ^ 2) = N3.frac (116238671266164067619393164482212548946352081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt10 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39523103130000000 : Int) * (39523103130000000 : Int) * (1000595834683202710550586396510028081 : Int) = (1562075681024615796900000000000000 : Int) * 1000297872977446009 * 1000297872977446009 := rfl
  have hBridge14 : (q11EdgeS000G022082Y * q11EdgeS000G022082Y) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G022082Y ^ 2) = (q11EdgeS000G022082Y * q11EdgeS000G022082Y) := pow_two q11EdgeS000G022082Y
  have hBridge16 : (q11EdgeS000G022082Y ^ 2) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := hBridge15.trans hBridge14
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116238671266164067619393164482212548946352081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (116277723158189683014315664482212548946352081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P00U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (116277723158189683014315664482212548946352081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P00LogArgument = N3.frac (116277723158189683014315664482212548946352081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116277723158189683014315664482212548946352081 : Int) * 25014895867080067763764659912750702025000000 = (116277723158189683014315664482212548946352081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082P00U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P00AtanArgument_exact : q11EdgeS000G022082P00U / q11EdgeS000G022082Y = q11EdgeS000G022082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P00U = N3.frac (10781403956172130535991) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781403956172130535991 : Int) * 1000297872977446009 * (65871838550000000000 : Int) = (3593801318724043511997 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P00U / q11EdgeS000G022082Y) = N3.frac (3593801318724043511997) (65871838550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P00AtanArgument = N3.frac (3593801318724043511997) (65871838550000000000) := rfl
  have hInt10 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3593801318724043511997 : Int) * 65871838550000000000 = (3593801318724043511997 : Int) * 65871838550000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P00U / q11EdgeS000G022082Y) = q11EdgeS000G022082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P00LogK : Int := 2
def q11EdgeS000G022082P00LogDown : Rat := ((638862886653 : Rat) / 549755813888)
def q11EdgeS000G022082P00LogUp : Rat := ((1277725773307 : Rat) / 1099511627776)
def q11EdgeS000G022082P00LogY : Rat := ((89107072765 : Rat) / 1188618700541)
theorem q11EdgeS000G022082P00LogK_exact : logRed q11EdgeS000G022082P00LogArgument = q11EdgeS000G022082P00LogK := by
  have hBridge1 : q11EdgeS000G022082P00LogArgument = N3.frac (116277723158189683014315664482212548946352081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8292229188496743544535392755512232135777679 : Int) * 116277723158189683014315664482212548946352081 + (38545094693485658056754203844220292461588283 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P00LogArgument.num = (116277723158189683014315664482212548946352081 : Int) ∧ q11EdgeS000G022082P00LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (-8292229188496743544535392755512232135777679) (38545094693485658056754203844220292461588283) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116277723158189683014315664482212548946352081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116277723158189683014315664482212548946352081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116277723158189683014315664482212548946352081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116277723158189683014315664482212548946352081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (116277723158189683014315664482212548946352081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P00LogArgument / pow2z (2 : Int)) = N3.frac (116277723158189683014315664482212548946352081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100059583468320271055058639651002808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100059583468320271055058639651002808099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116277723158189683014315664482212548946352081 : Int) * 3 ≤ (4 : Int) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51405164398712035177287565157373585560943757 rfl
  have hBridge42 : (q11EdgeS000G022082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100059583468320271055058639651002808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100059583468320271055058639651002808099999999 rfl
  have hInt45 : (2 : Int) * 100059583468320271055058639651002808100000000 ≤ (116277723158189683014315664482212548946352081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148714002537928506932829714144632030639056243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116277723158189683014315664482212548946352081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G022082P00LogDown_exact : rdn (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK) = q11EdgeS000G022082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogArgument = N3.frac (116277723158189683014315664482212548946352081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116277723158189683014315664482212548946352081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (116277723158189683014315664482212548946352081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK) = N3.frac (116277723158189683014315664482212548946352081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100059583468320271055058639651002808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277725773306 : Int) * 100059583468320271055058639651002808100000000 ≤ (116277723158189683014315664482212548946352081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12458029739345714278630952067629698915001856 rfl
  have hInt18 : (116277723158189683014315664482212548946352081 : Int) * 1099511627776 < ((1277725773306 : Int)+1) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87601553728974556776427687583373109184998143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK)) = N3.frac (1277725773306) 1099511627776 := root129_rdn_cert (1277725773306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P00LogDown = N3.frac (638862886653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277725773306 : Int) * 549755813888 = (638862886653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK)) = q11EdgeS000G022082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P00LogUp_exact : rup (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK) = q11EdgeS000G022082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogArgument = N3.frac (116277723158189683014315664482212548946352081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116277723158189683014315664482212548946352081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (116277723158189683014315664482212548946352081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK) = N3.frac (116277723158189683014315664482212548946352081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100059583468320271055058639651002808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277725773307 : Int)-1) * 100059583468320271055058639651002808100000000 < (116277723158189683014315664482212548946352081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12458029739345714278630952067629698915001855 rfl
  have hInt18 : (116277723158189683014315664482212548946352081 : Int) * 1099511627776 ≤ (1277725773307 : Int) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87601553728974556776427687583373109184998144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK)) = N3.frac (1277725773307) 1099511627776 := root129_rup_cert (1277725773307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P00LogUp = N3.frac (1277725773307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277725773307 : Int) * 1099511627776 = (1277725773307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P00LogArgument / pow2z q11EdgeS000G022082P00LogK)) = q11EdgeS000G022082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P00LogY_exact : logCoordinate q11EdgeS000G022082P00LogDown = q11EdgeS000G022082P00LogY := by
  have hBridge1 : q11EdgeS000G022082P00LogDown = N3.frac (638862886653) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638862886653 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89107072765 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P00LogDown - (1 : Rat)) = N3.frac (89107072765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638862886653 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188618700541 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P00LogDown + (1 : Rat)) = N3.frac (1188618700541) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89107072765 : Int) * 549755813888 * (1188618700541 : Int) = (89107072765 : Int) * 549755813888 * (1188618700541 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P00LogDown - (1 : Rat)) / (q11EdgeS000G022082P00LogDown + (1 : Rat))) = N3.frac (89107072765) (1188618700541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P00LogDown = ((q11EdgeS000G022082P00LogDown - (1 : Rat)) / (q11EdgeS000G022082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P00LogDown = N3.frac (89107072765) (1188618700541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt23 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89107072765 : Int) * 1188618700541 = (89107072765 : Int) * 1188618700541 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P00LogDown = q11EdgeS000G022082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P00LogH0 : Rat := ((3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868 : Rat) / 3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893)
def q11EdgeS000G022082P00LogH1 : Rat := ((923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911 : Rat) / 2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853)
def q11EdgeS000G022082P00LogH2 : Rat := ((1962167670971024667078936894681989508171639033990927158990402556884000161888 : Rat) / 9771440487975071600280106831711226194809872288815196859286629637124187340065)
def q11EdgeS000G022082P00LogH3 : Rat := ((198476158583957673091102177145887319531248962011039 : Rat) / 1383258888403644650098824504211180092359846206658373)
def q11EdgeS000G022082P00LogH4 : Rat := ((15612419201784252813326516 : Rat) / 139868627112301767935575419)
def q11EdgeS000G022082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P00LogP1 : Rat := ((7940070416747004745225 : Rat) / 1412814415275775433692681)
def q11EdgeS000G022082P00LogP2 : Rat := ((63044718222900953612903295616588667160300625 : Rat) / 1996044572011031241123844883421616294891552967761)
def q11EdgeS000G022082P00LogP3 : Rat := ((500579502093806659153881815008194524575006398824512692612533265625 : Rat) / 2820040544870150533991372823004682884505013647565713379303500616774657241)
def q11EdgeS000G022082P00LogP4 : Rat := ((3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625 : Rat) / 3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121)
def q11EdgeS000G022082P00LogP5 : Rat := ((31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625 : Rat) / 5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401)
def q11EdgeS000G022082P00LogP6 : Rat := ((250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625 : Rat) / 7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081)
theorem q11EdgeS000G022082P00LogH6_exact : hsum (q11EdgeS000G022082P00LogY ^ 2) 6 0 = q11EdgeS000G022082P00LogH6 := by
  have hBridge1 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt2 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge6 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge8 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P00LogH5_exact : hsum (q11EdgeS000G022082P00LogY ^ 2) 5 1 = q11EdgeS000G022082P00LogH5 := by
  have hBridge1 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt2 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge6 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge8 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7940070416747004745225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1412814415275775433692681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH6)) = q11EdgeS000G022082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 5 0 q11EdgeS000G022082P00LogH6 q11EdgeS000G022082P00LogH5 q11EdgeS000G022082P00LogH6_exact hBridge32
theorem q11EdgeS000G022082P00LogH4_exact : hsum (q11EdgeS000G022082P00LogY ^ 2) 4 2 = q11EdgeS000G022082P00LogH4 := by
  have hBridge1 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt2 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge6 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge8 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogH4 = N3.frac (15612419201784252813326516) (139868627112301767935575419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15540958568033529770619491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7940070416747004745225 : Int) * (1 : Int) * (15540958568033529770619491 : Int) = (7940070416747004745225 : Int) * 1412814415275775433692681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH5) = N3.frac (7940070416747004745225) (15540958568033529770619491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15540958568033529770619491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139868627112301767935575419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15540958568033529770619491 + (7940070416747004745225 : Int) * 9) * (139868627112301767935575419 : Int) = (15612419201784252813326516 : Int) * 9 * 15540958568033529770619491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH5)) = N3.frac (15612419201784252813326516) (139868627112301767935575419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139868627112301767935575419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139868627112301767935575419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15612419201784252813326516 : Int) * 139868627112301767935575419 = (15612419201784252813326516 : Int) * 139868627112301767935575419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH5)) = q11EdgeS000G022082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 4 1 q11EdgeS000G022082P00LogH5 q11EdgeS000G022082P00LogH4 q11EdgeS000G022082P00LogH5_exact hBridge32
theorem q11EdgeS000G022082P00LogH3_exact : hsum (q11EdgeS000G022082P00LogY ^ 2) 3 3 = q11EdgeS000G022082P00LogH3 := by
  have hBridge1 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt2 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge6 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge8 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogH3 = N3.frac (198476158583957673091102177145887319531248962011039) (1383258888403644650098824504211180092359846206658373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P00LogH4 = N3.frac (15612419201784252813326516) (139868627112301767935575419) := rfl
  have hInt19 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139868627112301767935575419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197608412629092092871260643458740013194263743808339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7940070416747004745225 : Int) * (15612419201784252813326516 : Int) * (197608412629092092871260643458740013194263743808339 : Int) = (123963707837940031405933383878186619569316886100 : Int) * 1412814415275775433692681 * 139868627112301767935575419 := rfl
  have hBridge23 : ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH4) = N3.frac (123963707837940031405933383878186619569316886100) (197608412629092092871260643458740013194263743808339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197608412629092092871260643458740013194263743808339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1383258888403644650098824504211180092359846206658373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197608412629092092871260643458740013194263743808339 + (123963707837940031405933383878186619569316886100 : Int) * 7) * (1383258888403644650098824504211180092359846206658373 : Int) = (198476158583957673091102177145887319531248962011039 : Int) * 7 * 197608412629092092871260643458740013194263743808339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH4)) = N3.frac (198476158583957673091102177145887319531248962011039) (1383258888403644650098824504211180092359846206658373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1383258888403644650098824504211180092359846206658373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383258888403644650098824504211180092359846206658373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198476158583957673091102177145887319531248962011039 : Int) * 1383258888403644650098824504211180092359846206658373 = (198476158583957673091102177145887319531248962011039 : Int) * 1383258888403644650098824504211180092359846206658373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH4)) = q11EdgeS000G022082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 3 2 q11EdgeS000G022082P00LogH4 q11EdgeS000G022082P00LogH3 q11EdgeS000G022082P00LogH4_exact hBridge32
theorem q11EdgeS000G022082P00LogH2_exact : hsum (q11EdgeS000G022082P00LogY ^ 2) 2 4 = q11EdgeS000G022082P00LogH2 := by
  have hBridge1 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt2 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge6 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge8 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogH2 = N3.frac (1962167670971024667078936894681989508171639033990927158990402556884000161888) (9771440487975071600280106831711226194809872288815196859286629637124187340065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P00LogH3 = N3.frac (198476158583957673091102177145887319531248962011039) (1383258888403644650098824504211180092359846206658373) := rfl
  have hInt19 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1383258888403644650098824504211180092359846206658373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1954288097595014320056021366342245238961974457763039371857325927424837468013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7940070416747004745225 : Int) * (198476158583957673091102177145887319531248962011039 : Int) * (1954288097595014320056021366342245238961974457763039371857325927424837468013 : Int) = (1575914675202069404583105667948853841932915245577557426615325891832538775 : Int) * 1412814415275775433692681 * 1383258888403644650098824504211180092359846206658373 := rfl
  have hBridge23 : ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH3) = N3.frac (1575914675202069404583105667948853841932915245577557426615325891832538775) (1954288097595014320056021366342245238961974457763039371857325927424837468013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1954288097595014320056021366342245238961974457763039371857325927424837468013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9771440487975071600280106831711226194809872288815196859286629637124187340065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1954288097595014320056021366342245238961974457763039371857325927424837468013 + (1575914675202069404583105667948853841932915245577557426615325891832538775 : Int) * 5) * (9771440487975071600280106831711226194809872288815196859286629637124187340065 : Int) = (1962167670971024667078936894681989508171639033990927158990402556884000161888 : Int) * 5 * 1954288097595014320056021366342245238961974457763039371857325927424837468013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH3)) = N3.frac (1962167670971024667078936894681989508171639033990927158990402556884000161888) (9771440487975071600280106831711226194809872288815196859286629637124187340065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9771440487975071600280106831711226194809872288815196859286629637124187340065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9771440487975071600280106831711226194809872288815196859286629637124187340065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1962167670971024667078936894681989508171639033990927158990402556884000161888 : Int) * 9771440487975071600280106831711226194809872288815196859286629637124187340065 = (1962167670971024667078936894681989508171639033990927158990402556884000161888 : Int) * 9771440487975071600280106831711226194809872288815196859286629637124187340065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH3)) = q11EdgeS000G022082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 2 3 q11EdgeS000G022082P00LogH3 q11EdgeS000G022082P00LogH2 q11EdgeS000G022082P00LogH3_exact hBridge32
theorem q11EdgeS000G022082P00LogH1_exact : hsum (q11EdgeS000G022082P00LogY ^ 2) 1 5 = q11EdgeS000G022082P00LogH1 := by
  have hBridge1 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt2 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge6 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge8 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogH1 = N3.frac (923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911) (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P00LogH2 = N3.frac (1962167670971024667078936894681989508171639033990927158990402556884000161888) (9771440487975071600280106831711226194809872288815196859286629637124187340065) := rfl
  have hInt19 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9771440487975071600280106831711226194809872288815196859286629637124187340065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7940070416747004745225 : Int) * (1962167670971024667078936894681989508171639033990927158990402556884000161888 : Int) * (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) = (3115949895394880702684431576796772864366358714794011483933536285441713111874288123243600838996960 : Int) * 1412814415275775433692681 * 9771440487975071600280106831711226194809872288815196859286629637124187340065 := rfl
  have hBridge23 : ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH2) = N3.frac (3115949895394880702684431576796772864366358714794011483933536285441713111874288123243600838996960) (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 + (3115949895394880702684431576796772864366358714794011483933536285441713111874288123243600838996960 : Int) * 3) * (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) = (923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911 : Int) * 3 * 2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH2)) = N3.frac (923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911) (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911 : Int) * 2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 = (923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911 : Int) * 2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH2)) = q11EdgeS000G022082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 1 4 q11EdgeS000G022082P00LogH2 q11EdgeS000G022082P00LogH1 q11EdgeS000G022082P00LogH2_exact hBridge32
theorem q11EdgeS000G022082P00LogH0_exact : hsum (q11EdgeS000G022082P00LogY ^ 2) 0 6 = q11EdgeS000G022082P00LogH0 := by
  have hBridge1 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt2 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge6 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge8 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P00LogH0 = N3.frac (3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868) (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P00LogH1 = N3.frac (923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911) (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853) := rfl
  have hInt19 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7940070416747004745225 : Int) * (923464748523430784429777818377190735484901823320017488072779275341047096723902060065067789775567911 : Int) * (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) = (7332375130659605003469566393215641364133160070319859211012615206353717321993944278677064183178252660953672943286240474975 : Int) * 1412814415275775433692681 * 2761046395884107711181280160401181887861606393815670429766537217166816150836083315825472566809712853 := rfl
  have hBridge23 : ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH1) = N3.frac (7332375130659605003469566393215641364133160070319859211012615206353717321993944278677064183178252660953672943286240474975) (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 + (7332375130659605003469566393215641364133160070319859211012615206353717321993944278677064183178252660953672943286240474975 : Int) * 1) * (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) = (3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868 : Int) * 1 * 3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH1)) = N3.frac (3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868) (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868 : Int) * 3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 = (3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868 : Int) * 3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P00LogY ^ 2) * q11EdgeS000G022082P00LogH1)) = q11EdgeS000G022082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 0 5 q11EdgeS000G022082P00LogH1 q11EdgeS000G022082P00LogH0 q11EdgeS000G022082P00LogH1_exact hBridge32
theorem q11EdgeS000G022082P00LogP0_exact : (q11EdgeS000G022082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P00LogP0 := by
  have hBridge1 : q11EdgeS000G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P00LogP1_exact : (q11EdgeS000G022082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P00LogP1 := by
  have hBridge1 : q11EdgeS000G022082P00LogP1 = N3.frac (7940070416747004745225) (1412814415275775433692681) := rfl
  have hBridge2 : q11EdgeS000G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt4 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge8 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge10 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7940070416747004745225 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1 * 1412814415275775433692681 := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogP0 * (q11EdgeS000G022082P00LogY ^ 2)) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7940070416747004745225 : Int) * 1412814415275775433692681 = (7940070416747004745225 : Int) * 1412814415275775433692681 := rfl
  have hBridge19 : (q11EdgeS000G022082P00LogP0 * (q11EdgeS000G022082P00LogY ^ 2)) = q11EdgeS000G022082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 0 q11EdgeS000G022082P00LogP0 q11EdgeS000G022082P00LogP1 q11EdgeS000G022082P00LogP0_exact hBridge19
theorem q11EdgeS000G022082P00LogP2_exact : (q11EdgeS000G022082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P00LogP2 := by
  have hBridge1 : q11EdgeS000G022082P00LogP2 = N3.frac (63044718222900953612903295616588667160300625) (1996044572011031241123844883421616294891552967761) := rfl
  have hBridge2 : q11EdgeS000G022082P00LogP1 = N3.frac (7940070416747004745225) (1412814415275775433692681) := rfl
  have hBridge3 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt4 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge8 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge10 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge9.trans hBridge8
  have hInt11 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1996044572011031241123844883421616294891552967761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7940070416747004745225 : Int) * (7940070416747004745225 : Int) * (1996044572011031241123844883421616294891552967761 : Int) = (63044718222900953612903295616588667160300625 : Int) * 1412814415275775433692681 * 1412814415275775433692681 := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogP1 * (q11EdgeS000G022082P00LogY ^ 2)) = N3.frac (63044718222900953612903295616588667160300625) (1996044572011031241123844883421616294891552967761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1996044572011031241123844883421616294891552967761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996044572011031241123844883421616294891552967761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63044718222900953612903295616588667160300625 : Int) * 1996044572011031241123844883421616294891552967761 = (63044718222900953612903295616588667160300625 : Int) * 1996044572011031241123844883421616294891552967761 := rfl
  have hBridge19 : (q11EdgeS000G022082P00LogP1 * (q11EdgeS000G022082P00LogY ^ 2)) = q11EdgeS000G022082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 1 q11EdgeS000G022082P00LogP1 q11EdgeS000G022082P00LogP2 q11EdgeS000G022082P00LogP1_exact hBridge19
theorem q11EdgeS000G022082P00LogP3_exact : (q11EdgeS000G022082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P00LogP3 := by
  have hBridge1 : q11EdgeS000G022082P00LogP3 = N3.frac (500579502093806659153881815008194524575006398824512692612533265625) (2820040544870150533991372823004682884505013647565713379303500616774657241) := rfl
  have hBridge2 : q11EdgeS000G022082P00LogP2 = N3.frac (63044718222900953612903295616588667160300625) (1996044572011031241123844883421616294891552967761) := rfl
  have hBridge3 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt4 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge8 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge10 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge9.trans hBridge8
  have hInt11 : (1996044572011031241123844883421616294891552967761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2820040544870150533991372823004682884505013647565713379303500616774657241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63044718222900953612903295616588667160300625 : Int) * (7940070416747004745225 : Int) * (2820040544870150533991372823004682884505013647565713379303500616774657241 : Int) = (500579502093806659153881815008194524575006398824512692612533265625 : Int) * 1996044572011031241123844883421616294891552967761 * 1412814415275775433692681 := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogP2 * (q11EdgeS000G022082P00LogY ^ 2)) = N3.frac (500579502093806659153881815008194524575006398824512692612533265625) (2820040544870150533991372823004682884505013647565713379303500616774657241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2820040544870150533991372823004682884505013647565713379303500616774657241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2820040544870150533991372823004682884505013647565713379303500616774657241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (500579502093806659153881815008194524575006398824512692612533265625 : Int) * 2820040544870150533991372823004682884505013647565713379303500616774657241 = (500579502093806659153881815008194524575006398824512692612533265625 : Int) * 2820040544870150533991372823004682884505013647565713379303500616774657241 := rfl
  have hBridge19 : (q11EdgeS000G022082P00LogP2 * (q11EdgeS000G022082P00LogY ^ 2)) = q11EdgeS000G022082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 2 q11EdgeS000G022082P00LogP2 q11EdgeS000G022082P00LogP3 q11EdgeS000G022082P00LogP2_exact hBridge19
theorem q11EdgeS000G022082P00LogP4_exact : (q11EdgeS000G022082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P00LogP4 := by
  have hBridge1 : q11EdgeS000G022082P00LogP4 = N3.frac (3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625) (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121) := rfl
  have hBridge2 : q11EdgeS000G022082P00LogP3 = N3.frac (500579502093806659153881815008194524575006398824512692612533265625) (2820040544870150533991372823004682884505013647565713379303500616774657241) := rfl
  have hBridge3 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt4 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge8 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge10 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge9.trans hBridge8
  have hInt11 : (2820040544870150533991372823004682884505013647565713379303500616774657241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500579502093806659153881815008194524575006398824512692612533265625 : Int) * (7940070416747004745225 : Int) * (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 : Int) = (3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625 : Int) * 2820040544870150533991372823004682884505013647565713379303500616774657241 * 1412814415275775433692681 := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogP3 * (q11EdgeS000G022082P00LogY ^ 2)) = N3.frac (3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625) (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625 : Int) * 3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 = (3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625 : Int) * 3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 := rfl
  have hBridge19 : (q11EdgeS000G022082P00LogP3 * (q11EdgeS000G022082P00LogY ^ 2)) = q11EdgeS000G022082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 3 q11EdgeS000G022082P00LogP3 q11EdgeS000G022082P00LogP4 q11EdgeS000G022082P00LogP3_exact hBridge19
theorem q11EdgeS000G022082P00LogP5_exact : (q11EdgeS000G022082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P00LogP5 := by
  have hBridge1 : q11EdgeS000G022082P00LogP5 = N3.frac (31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625) (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401) := rfl
  have hBridge2 : q11EdgeS000G022082P00LogP4 = N3.frac (3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625) (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121) := rfl
  have hBridge3 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt4 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge8 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge10 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge9.trans hBridge8
  have hInt11 : (3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3974636495804979574597973988378604041441150212434603062585926976634736401730040375390625 : Int) * (7940070416747004745225 : Int) * (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 : Int) = (31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625 : Int) * 3984193933454700881935469206928112392296690322966335396488509692881408587065055289791446705353121 * 1412814415275775433692681 := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogP4 * (q11EdgeS000G022082P00LogY ^ 2)) = N3.frac (31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625) (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625 : Int) * 5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 = (31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625 : Int) * 5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 := rfl
  have hBridge19 : (q11EdgeS000G022082P00LogP4 * (q11EdgeS000G022082P00LogY ^ 2)) = q11EdgeS000G022082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 4 q11EdgeS000G022082P00LogP4 q11EdgeS000G022082P00LogP5 q11EdgeS000G022082P00LogP4_exact hBridge19
theorem q11EdgeS000G022082P00LogP6_exact : (q11EdgeS000G022082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P00LogP6 := by
  have hBridge1 : q11EdgeS000G022082P00LogP6 = N3.frac (250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625) (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081) := rfl
  have hBridge2 : q11EdgeS000G022082P00LogP5 = N3.frac (31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625) (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401) := rfl
  have hBridge3 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hInt4 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge8 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge10 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge9.trans hBridge8
  have hInt11 : (5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31558893657664098748660423907071370197814851029582008868212180532854798852186470596784018066097637187978515625 : Int) * (7940070416747004745225 : Int) * (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 : Int) = (250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625 : Int) * 5628926622439094965425862754957226616775608585660301666175121613962566546164417509511929052235133272092424456987098207401 * 1412814415275775433692681 := rfl
  have hBridge15 : (q11EdgeS000G022082P00LogP5 * (q11EdgeS000G022082P00LogY ^ 2)) = N3.frac (250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625) (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625 : Int) * 7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 = (250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625 : Int) * 7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 := rfl
  have hBridge19 : (q11EdgeS000G022082P00LogP5 * (q11EdgeS000G022082P00LogY ^ 2)) = q11EdgeS000G022082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00LogY ^ 2) 5 q11EdgeS000G022082P00LogP5 q11EdgeS000G022082P00LogP6 q11EdgeS000G022082P00LogP5_exact hBridge19
def q11EdgeS000G022082P00LogPositive : QI := ⟨((1689410625161 : Rat) / 1099511627776), ((1689410625163 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P00LogPositive_exact : logPos q11EdgeS000G022082P00LogArgument q11EdgeS000G022082P00LogK = q11EdgeS000G022082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P00LogArgument q11EdgeS000G022082P00LogK q11EdgeS000G022082P00LogDown q11EdgeS000G022082P00LogUp q11EdgeS000G022082P00LogY q11EdgeS000G022082P00LogH0 q11EdgeS000G022082P00LogP6 q11EdgeS000G022082P00LogPositive
    q11EdgeS000G022082P00LogDown_exact q11EdgeS000G022082P00LogUp_exact q11EdgeS000G022082P00LogY_exact q11EdgeS000G022082P00LogH0_exact q11EdgeS000G022082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P00LogDown = N3.frac (638862886653) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082P00LogUp = N3.frac (1277725773307) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P00LogY = N3.frac (89107072765) (1188618700541) := rfl
  have hBridge7 : q11EdgeS000G022082P00LogH0 = N3.frac (3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868) (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893) := rfl
  have hBridge8 : q11EdgeS000G022082P00LogP6 = N3.frac (250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625) (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638862886653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638862886652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188618700541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188618700540 rfl
  have hInt15 : (0 : Int) * 1188618700541 ≤ (89107072765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89107072765 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G022082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89107072765 : Int) * (3908178524480952416043592455578573686789629909932908913870371893682412333813935278370443897382125610221003821635345298203868 : Int) * (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 : Int) = (348246348159534560792898946351244995683677871631812110856364346107969559629891800820755674989379259760333015265803794782952689680455020 : Int) * 1188618700541 * 3900846149350292811040122889185358045425496749862589054659359278476058616491941334091766833198947357560050148692059057728893 := rfl
  have hBridge21 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0) = N3.frac (348246348159534560792898946351244995683677871631812110856364346107969559629891800820755674989379259760333015265803794782952689680455020) (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (348246348159534560792898946351244995683677871631812110856364346107969559629891800820755674989379259760333015265803794782952689680455020 : Int) * (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 : Int) = (696492696319069121585797892702489991367355743263624221712728692215939119259783601641511349978758519520666030531607589565905379360910040 : Int) * 1 * 4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) = N3.frac (696492696319069121585797892702489991367355743263624221712728692215939119259783601641511349978758519520666030531607589565905379360910040) (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9452643161220720322632452906584325734735507915243401113820533154879027233436261335121518090942833022592541950803047310645375231366692118029040463657763755821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89107072765 : Int) * (250579837916483385455867489948928840978996114475941590105415414932614034910063455859474823490573980723586705435236626497226806640625 : Int) * (9452643161220720322632452906584325734735507915243401113820533154879027233436261335121518090942833022592541950803047310645375231366692118029040463657763755821 : Int) = (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125 : Int) * 1188618700541 * 7952628674711535507235004965991354542995314735905581698904462344208208322163887067257864265097232994209950508885199337128452034264814753033732081 := rfl
  have hBridge31 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) = N3.frac (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125) (9452643161220720322632452906584325734735507915243401113820533154879027233436261335121518090942833022592541950803047310645375231366692118029040463657763755821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188618700541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89107072765 : Int) * (89107072765 : Int) * (1412814415275775433692681 : Int) = (7940070416747004745225 : Int) * 1188618700541 * 1188618700541 := rfl
  have hBridge36 : (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) = N3.frac (7940070416747004745225) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G022082P00LogY ^ 2) = (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogY) := pow_two q11EdgeS000G022082P00LogY
  have hBridge38 : (q11EdgeS000G022082P00LogY ^ 2) = N3.frac (7940070416747004745225) (1412814415275775433692681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1412814415275775433692681 - (7940070416747004745225 : Int) * 1) * (1412814415275775433692681 : Int) = (1404874344859028428947456 : Int) * 1 * 1412814415275775433692681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2)) = N3.frac (1404874344859028428947456) (1412814415275775433692681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9452643161220720322632452906584325734735507915243401113820533154879027233436261335121518090942833022592541950803047310645375231366692118029040463657763755821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1412814415275775433692681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9399518949354702395140283686885217754615214617732570306888043609042500927648990274782792740390326706019694661377762817983458361567614393975113788477560324096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404874344859028428947456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125 : Int) * 1412814415275775433692681 * (9399518949354702395140283686885217754615214617732570306888043609042500927648990274782792740390326706019694661377762817983458361567614393975113788477560324096 : Int) = (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125 : Int) * 9452643161220720322632452906584325734735507915243401113820533154879027233436261335121518090942833022592541950803047310645375231366692118029040463657763755821 * (1404874344859028428947456 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))) = N3.frac (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125) (9399518949354702395140283686885217754615214617732570306888043609042500927648990274782792740390326706019694661377762817983458361567614393975113788477560324096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9399518949354702395140283686885217754615214617732570306888043609042500927648990274782792740390326706019694661377762817983458361567614393975113788477560324096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125 : Int) * (4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 : Int) = (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125 : Int) * 1 * 9399518949354702395140283686885217754615214617732570306888043609042500927648990274782792740390326706019694661377762817983458361567614393975113788477560324096 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2)))) = N3.frac (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125) (4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G022082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G022082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G022082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G022082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277725773307 : Int) * 549755813888 - (638862886653 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G022082P00LogUp - q11EdgeS000G022082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277725773306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638862886653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1277725773306 : Int) = (1 : Int) * 1099511627776 * (638862886653 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G022082P00LogUp - q11EdgeS000G022082P00LogDown) / q11EdgeS000G022082P00LogDown) = N3.frac (1) (1277725773306) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((696492696319069121585797892702489991367355743263624221712728692215939119259783601641511349978758519520666030531607589565905379360910040 : Int) * 4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 - (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125 : Int) * 4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113) * (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) = (163080786740053254393127091531051177869885559193047245806847991903506350781842066317702267296510245256887223733134170549025694550794525052593029207512419096165 : Int) * 4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 * 4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) = N3.frac (163080786740053254393127091531051177869885559193047245806847991903506350781842066317702267296510245256887223733134170549025694550794525052593029207512419096165) (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G022082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((163080786740053254393127091531051177869885559193047245806847991903506350781842066317702267296510245256887223733134170549025694550794525052593029207512419096165 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088) * (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 : Int) = (795413756476576925252003570408848893391999221572366095748415954055925412635239842645087626150800971281752513644985042231254029884820462784654497921814466002545862935675262121 : Int) * 1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) + ((q11EdgeS000G022082P00LogK : Rat) * L2.lo)) = N3.frac (795413756476576925252003570408848893391999221572366095748415954055925412635239842645087626150800971281752513644985042231254029884820462784654497921814466002545862935675262121) (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((696492696319069121585797892702489991367355743263624221712728692215939119259783601641511349978758519520666030531607589565905379360910040 : Int) * 4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 + (22328435850665991020729527123077108366922520609259997111413055398953106380391274592037588711460106991952347913004251072281516130034757080078125 : Int) * 4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113) * (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) = (163080786740063570130490099218902754911416420817112764011369470022171823613436382652850008065371766622871918302564452533761502514789919113045105265283415189915 : Int) * 4636618681051108652476364927156450822037473596251089522459097246985864143513997580526561835723695506272092500113149067963345700330431113 * 4699759474677351197570141843442608877307607308866285153444021804521250463824495137391396370195163353009847330688881408991729180783807196987556894238780162048 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) = N3.frac (163080786740063570130490099218902754911416420817112764011369470022171823613436382652850008065371766622871918302564452533761502514789919113045105265283415189915) (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277725773306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((163080786740063570130490099218902754911416420817112764011369470022171823613436382652850008065371766622871918302564452533761502514789919113045105265283415189915 : Int) * 1277725773306 + (1 : Int) * 1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088) * (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) = (163080786740913239489386618325758375893820618302172316659150246030847240367505200618532852657439380896738798161410353340821677514106205027057325767637159422363 : Int) * 1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 * 1277725773306 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) + ((q11EdgeS000G022082P00LogUp - q11EdgeS000G022082P00LogDown) / q11EdgeS000G022082P00LogDown)) = N3.frac (163080786740913239489386618325758375893820618302172316659150246030847240367505200618532852657439380896738798161410353340821677514106205027057325767637159422363) (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G022082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((163080786740913239489386618325758375893820618302172316659150246030847240367505200618532852657439380896738798161410353340821677514106205027057325767637159422363 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088) * (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 : Int) = (795413756476986998102436355286629871727004249648917321483898345749058344023405446461367706505117707690618632815796861432192508559751961877432930501640277031601578155715734359 : Int) * 1085644438650468126638702765835242650658057288348111870445569036844408857143458376737412561515082734545274733389131605477089440761059462504125642569158217433088 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) + ((q11EdgeS000G022082P00LogUp - q11EdgeS000G022082P00LogDown) / q11EdgeS000G022082P00LogDown)) + ((q11EdgeS000G022082P00LogK : Rat) * L2.hi)) = N3.frac (795413756476986998102436355286629871727004249648917321483898345749058344023405446461367706505117707690618632815796861432192508559751961877432930501640277031601578155715734359) (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689410625161 : Int) * 517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 ≤ (795413756476576925252003570408848893391999221572366095748415954055925412635239842645087626150800971281752513644985042231254029884820462784654497921814466002545862935675262121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413997387742022252853227934716027186350456364354271563297653521658721799448057321618373727861410132251568686144047255239757881338165121979828525244382732498893436396184272896 rfl
  have hInt114 : (795413756476576925252003570408848893391999221572366095748415954055925412635239842645087626150800971281752513644985042231254029884820462784654497921814466002545862935675262121 : Int) * 1099511627776 < ((1689410625161 : Int)+1) * 517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103678221203093850623631523175075914740002166237746502367386035247219618791277918143652373019729019581619720508942897823582039068681621844236512754369011501106563603815727103 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) + ((q11EdgeS000G022082P00LogK : Rat) * L2.lo))) = N3.frac (1689410625161) 1099511627776 := root129_rdn_cert (1689410625161 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689410625163 : Int)-1) * 517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 < (795413756476986998102436355286629871727004249648917321483898345749058344023405446461367706505117707690618632815796861432192508559751961877432930501640277031601578155715734359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347201646083001636422169180756092746853418378430520788734824036505266735900750881355221304172582348373682996494735416883414093728000030505912030342054062281491083399301955583 rfl
  have hInt118 : (795413756476986998102436355286629871727004249648917321483898345749058344023405446461367706505117707690618632815796861432192508559751961877432930501640277031601578155715734359 : Int) * 1099511627776 ≤ (1689410625163 : Int) * 517675608945116103476859457891103101090458530592018065665039556905941418239335239762026100881139151833188406652990153063339920406846743824065037998751744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170473962862114467054690277135010354237040152161497276930215520400674682338584358406804796708556803459505410158254736179925826678846713318153007656697681718508916600698044416 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) + ((q11EdgeS000G022082P00LogUp - q11EdgeS000G022082P00LogDown) / q11EdgeS000G022082P00LogDown)) + ((q11EdgeS000G022082P00LogK : Rat) * L2.hi))) = N3.frac (1689410625163) 1099511627776 := root129_rup_cert (1689410625163 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G022082P00LogPositive.lo = N3.frac (1689410625161) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G022082P00LogPositive.hi = N3.frac (1689410625163) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689410625161 : Int) * 1099511627776 = (1689410625161 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) + ((q11EdgeS000G022082P00LogK : Rat) * L2.lo))) = q11EdgeS000G022082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689410625163 : Int) * 1099511627776 = (1689410625163 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P00LogY * q11EdgeS000G022082P00LogP6) / ((1 : Rat) - (q11EdgeS000G022082P00LogY ^ 2))))) + ((q11EdgeS000G022082P00LogUp - q11EdgeS000G022082P00LogDown) / q11EdgeS000G022082P00LogDown)) + ((q11EdgeS000G022082P00LogK : Rat) * L2.hi))) = q11EdgeS000G022082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G022082P00LogValue : QI := ⟨((1689410625161 : Rat) / 1099511627776), ((1689410625163 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P00LogValue_exact : logI q11EdgeS000G022082P00LogArgument = q11EdgeS000G022082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P00LogArgument q11EdgeS000G022082P00LogK q11EdgeS000G022082P00LogPositive q11EdgeS000G022082P00LogValue q11EdgeS000G022082P00LogK_exact q11EdgeS000G022082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P00LogArgument = N3.frac (116277723158189683014315664482212548946352081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (116277723158189683014315664482212548946352081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116277723158189683014315664482212548946352080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P00LogPositive.lo = N3.frac (1689410625161) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G022082P00LogPositive.hi = N3.frac (1689410625163) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082P00LogValue.lo = N3.frac (1689410625161) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G022082P00LogValue.hi = N3.frac (1689410625163) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689410625161 : Int) * 1099511627776 = (1689410625161 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G022082P00LogPositive.lo = q11EdgeS000G022082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689410625163 : Int) * 1099511627776 = (1689410625163 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082P00LogPositive.hi = q11EdgeS000G022082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P00AtanMagnitude : Rat := ((3593801318724043511997 : Rat) / 65871838550000000000)
def q11EdgeS000G022082P00AtanReduced : Rat := ((65871838550000000000 : Rat) / 3593801318724043511997)
def q11EdgeS000G022082P00AtanRatio : Rat := ((65871838550000000000 : Rat) / 3593801318724043511997)
def q11EdgeS000G022082P00AtanDown : Rat := ((5038317787 : Rat) / 274877906944)
def q11EdgeS000G022082P00AtanUp : Rat := ((20153271149 : Rat) / 1099511627776)
def q11EdgeS000G022082P00AtanIndex : Nat := 0
theorem q11EdgeS000G022082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P00AtanArgument = q11EdgeS000G022082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P00AtanArgument = N3.frac (3593801318724043511997) (65871838550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt5 : (0 : Int) * 65871838550000000000 ≤ (3593801318724043511997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593801318724043511997 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P00AtanMagnitude = N3.frac (3593801318724043511997) (65871838550000000000) := rfl
  have hInt8 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593801318724043511997 : Int) * 65871838550000000000 = (3593801318724043511997 : Int) * 65871838550000000000 := rfl
  have hBridge11 : q11EdgeS000G022082P00AtanArgument = q11EdgeS000G022082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P00AtanMagnitude = q11EdgeS000G022082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P00AtanMagnitude = N3.frac (3593801318724043511997) (65871838550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt5 : (1 : Int) * 65871838550000000000 < (3593801318724043511997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3527929480174043511996 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65871838550000000000 * (3593801318724043511997 : Int) = (65871838550000000000 : Int) * 1 * (3593801318724043511997 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P00AtanMagnitude) = N3.frac (65871838550000000000) (3593801318724043511997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P00AtanReduced = N3.frac (65871838550000000000) (3593801318724043511997) := rfl
  have hInt14 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65871838550000000000 : Int) * 3593801318724043511997 = (65871838550000000000 : Int) * 3593801318724043511997 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P00AtanMagnitude) = q11EdgeS000G022082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P00AtanIndex_exact : atIdx q11EdgeS000G022082P00AtanReduced = q11EdgeS000G022082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P00AtanReduced = N3.frac (65871838550000000000) (3593801318724043511997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3593801318724043511997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593801318724043511996 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65871838550000000000 : Int) * 8 < (1 : Int) * 3593801318724043511997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3066826610324043511996 rfl
  have hBridge13 : q11EdgeS000G022082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P00AtanIndex]
theorem q11EdgeS000G022082P00AtanRatio_exact : (q11EdgeS000G022082P00AtanReduced - (q11EdgeS000G022082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P00AtanReduced * ((q11EdgeS000G022082P00AtanIndex : Rat) / 4)) = q11EdgeS000G022082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P00AtanReduced = N3.frac (65871838550000000000) (3593801318724043511997) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65871838550000000000 : Int) * 1 - (0 : Int) * 3593801318724043511997) * (3593801318724043511997 : Int) = (65871838550000000000 : Int) * 3593801318724043511997 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P00AtanReduced - ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (65871838550000000000) (3593801318724043511997) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65871838550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3593801318724043511997 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P00AtanReduced * ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P00AtanReduced * ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65871838550000000000 : Int) * 1 * (3593801318724043511997 : Int) = (65871838550000000000 : Int) * 3593801318724043511997 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P00AtanReduced - ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P00AtanReduced * ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65871838550000000000) (3593801318724043511997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P00AtanRatio = N3.frac (65871838550000000000) (3593801318724043511997) := rfl
  have hInt35 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3593801318724043511997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65871838550000000000 : Int) * 3593801318724043511997 = (65871838550000000000 : Int) * 3593801318724043511997 := rfl
  have hBridge38 : ((q11EdgeS000G022082P00AtanReduced - ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P00AtanReduced * ((q11EdgeS000G022082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P00AtanDown_exact : rdn q11EdgeS000G022082P00AtanRatio = q11EdgeS000G022082P00AtanDown := by
  have hBridge1 : q11EdgeS000G022082P00AtanRatio = N3.frac (65871838550000000000) (3593801318724043511997) := rfl
  have hInt2 : 0 < (3593801318724043511997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20153271148 : Int) * 3593801318724043511997 ≤ (65871838550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422749280574268037444 rfl
  have hInt4 : (65871838550000000000 : Int) * 1099511627776 < ((20153271148 : Int)+1) * 3593801318724043511997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3171052038149775474552 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P00AtanRatio) = N3.frac (20153271148) 1099511627776 := root129_rdn_cert (20153271148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20153271148 : Int) * 274877906944 = (5038317787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P00AtanRatio) = q11EdgeS000G022082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P00AtanUp_exact : rup q11EdgeS000G022082P00AtanRatio = q11EdgeS000G022082P00AtanUp := by
  have hBridge1 : q11EdgeS000G022082P00AtanRatio = N3.frac (65871838550000000000) (3593801318724043511997) := rfl
  have hInt2 : 0 < (3593801318724043511997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20153271149 : Int)-1) * 3593801318724043511997 < (65871838550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422749280574268037443 rfl
  have hInt4 : (65871838550000000000 : Int) * 1099511627776 ≤ (20153271149 : Int) * 3593801318724043511997 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3171052038149775474553 rfl
  have hBridge5 : (rup q11EdgeS000G022082P00AtanRatio) = N3.frac (20153271149) 1099511627776 := root129_rup_cert (20153271149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P00AtanUp = N3.frac (20153271149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20153271149 : Int) * 1099511627776 = (20153271149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P00AtanRatio) = q11EdgeS000G022082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P00AtanH0 : Rat := ((8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G022082P00AtanH1 : Rat := ((37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G022082P00AtanH2 : Rat := ((298860171633426429292459632053690207984859043734488196373265548425966253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G022082P00AtanH3 : Rat := ((565042440165815677370306639642951960850429024079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G022082P00AtanH4 : Rat := ((830908039169952352414175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G022082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P00AtanP1 : Rat := ((25384646122800577369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G022082P00AtanP2 : Rat := ((644380258779814385295334550159754962161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G022082P00AtanP3 : Rat := ((16357364837644247939776510964293529502832180546933547934409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G022082P00AtanP4 : Rat := ((415225917905140554185548642770054173759555266730621791715693573035062541789921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G022082P00AtanP5 : Rat := ((10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G022082P00AtanP6 : Rat := ((267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G022082P00AtanH6_exact : hsum (-q11EdgeS000G022082P00AtanDown ^ 2) 6 0 = q11EdgeS000G022082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge8 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (-25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P00AtanH5_exact : hsum (-q11EdgeS000G022082P00AtanDown ^ 2) 5 1 = q11EdgeS000G022082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge8 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (-25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25384646122800577369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH6)) = q11EdgeS000G022082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P00AtanDown ^ 2) 5 0 q11EdgeS000G022082P00AtanH6 q11EdgeS000G022082P00AtanH5 q11EdgeS000G022082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d5f3d2e4cc944a0 : q11EdgeS000G022082P00AtanH4 = N3.frac (830908039169952352414175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanH4_exact : hsum (-q11EdgeS000G022082P00AtanDown ^ 2) 4 2 = q11EdgeS000G022082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge8 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (-25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P00AtanH4 = N3.frac (830908039169952352414175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8d5f3d2e4cc944a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25384646122800577369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-25384646122800577369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH5) = N3.frac (-25384646122800577369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-25384646122800577369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830908039169952352414175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH5)) = N3.frac (830908039169952352414175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830908039169952352414175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830908039169952352414175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH5)) = q11EdgeS000G022082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P00AtanDown ^ 2) 4 1 q11EdgeS000G022082P00AtanH5 q11EdgeS000G022082P00AtanH4 q11EdgeS000G022082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_56eab7bda4d10a6a : q11EdgeS000G022082P00AtanH3 = N3.frac (565042440165815677370306639642951960850429024079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanH3_exact : hsum (-q11EdgeS000G022082P00AtanDown ^ 2) 3 3 = q11EdgeS000G022082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge8 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (-25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P00AtanH3 = N3.frac (565042440165815677370306639642951960850429024079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_56eab7bda4d10a6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P00AtanH4 = N3.frac (830908039169952352414175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8d5f3d2e4cc944a0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25384646122800577369 : Int) * (830908039169952352414175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-21092306534919361253514894149730451019805575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH4) = N3.frac (-21092306534919361253514894149730451019805575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-21092306534919361253514894149730451019805575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565042440165815677370306639642951960850429024079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH4)) = N3.frac (565042440165815677370306639642951960850429024079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565042440165815677370306639642951960850429024079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565042440165815677370306639642951960850429024079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH4)) = q11EdgeS000G022082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P00AtanDown ^ 2) 3 2 q11EdgeS000G022082P00AtanH4 q11EdgeS000G022082P00AtanH3 q11EdgeS000G022082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de41e484274a8bc9 : q11EdgeS000G022082P00AtanH2 = N3.frac (298860171633426429292459632053690207984859043734488196373265548425966253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanH2_exact : hsum (-q11EdgeS000G022082P00AtanDown ^ 2) 2 4 = q11EdgeS000G022082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge8 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (-25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P00AtanH2 = N3.frac (298860171633426429292459632053690207984859043734488196373265548425966253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de41e484274a8bc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P00AtanH3 = N3.frac (565042440165815677370306639642951960850429024079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_56eab7bda4d10a6a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-25384646122800577369 : Int) * (565042440165815677370306639642951960850429024079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-14343402387972950161646246236691384885922724528334259442256403468151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH3) = N3.frac (-14343402387972950161646246236691384885922724528334259442256403468151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-14343402387972950161646246236691384885922724528334259442256403468151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298860171633426429292459632053690207984859043734488196373265548425966253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH3)) = N3.frac (298860171633426429292459632053690207984859043734488196373265548425966253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298860171633426429292459632053690207984859043734488196373265548425966253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298860171633426429292459632053690207984859043734488196373265548425966253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH3)) = q11EdgeS000G022082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P00AtanDown ^ 2) 2 3 q11EdgeS000G022082P00AtanH3 q11EdgeS000G022082P00AtanH2 q11EdgeS000G022082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a57f91a79bf5575 : q11EdgeS000G022082P00AtanH1 = N3.frac (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanH1_exact : hsum (-q11EdgeS000G022082P00AtanDown ^ 2) 1 5 = q11EdgeS000G022082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge8 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (-25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P00AtanH1 = N3.frac (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a57f91a79bf5575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P00AtanH2 = N3.frac (298860171633426429292459632053690207984859043734488196373265548425966253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de41e484274a8bc9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25384646122800577369 : Int) * (298860171633426429292459632053690207984859043734488196373265548425966253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-7586459697113973303816319565871275897680476932700885436790202263141471723016523020109528357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH2) = N3.frac (-7586459697113973303816319565871275897680476932700885436790202263141471723016523020109528357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-7586459697113973303816319565871275897680476932700885436790202263141471723016523020109528357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH2)) = N3.frac (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH2)) = q11EdgeS000G022082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P00AtanDown ^ 2) 1 4 q11EdgeS000G022082P00AtanH2 q11EdgeS000G022082P00AtanH1 q11EdgeS000G022082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a78dea33e2637d4 : q11EdgeS000G022082P00AtanH0 = N3.frac (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanH0_exact : hsum (-q11EdgeS000G022082P00AtanDown ^ 2) 0 6 = q11EdgeS000G022082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge8 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (-25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P00AtanH0 = N3.frac (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a78dea33e2637d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P00AtanH1 = N3.frac (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a57f91a79bf5575
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25384646122800577369 : Int) * (37636838382964188900937060002239437140333455438013801026319085301805824947903445807249073980123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-955397823532583849699159067123459832451016402065285887142474220052412466926214335927089468008021961807699229636387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH1) = N3.frac (-955397823532583849699159067123459832451016402065285887142474220052412466926214335927089468008021961807699229636387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-955397823532583849699159067123459832451016402065285887142474220052412466926214335927089468008021961807699229636387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH1)) = N3.frac (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P00AtanDown ^ 2)) * q11EdgeS000G022082P00AtanH1)) = q11EdgeS000G022082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P00AtanDown ^ 2) 0 5 q11EdgeS000G022082P00AtanH1 q11EdgeS000G022082P00AtanH0 q11EdgeS000G022082P00AtanH1_exact hBridge33
theorem q11EdgeS000G022082P00AtanP0_exact : (q11EdgeS000G022082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ae303d32fccea41c : q11EdgeS000G022082P00AtanP1 = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanP1_exact : (q11EdgeS000G022082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P00AtanP1 = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae303d32fccea41c
  have hBridge2 : q11EdgeS000G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge10 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25384646122800577369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00AtanP0 * (q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25384646122800577369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (25384646122800577369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P00AtanP0 * (q11EdgeS000G022082P00AtanDown ^ 2)) = q11EdgeS000G022082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00AtanDown ^ 2) 0 q11EdgeS000G022082P00AtanP0 q11EdgeS000G022082P00AtanP1 q11EdgeS000G022082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cca237af807c92dd : q11EdgeS000G022082P00AtanP2 = N3.frac (644380258779814385295334550159754962161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanP2_exact : (q11EdgeS000G022082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P00AtanP2 = N3.frac (644380258779814385295334550159754962161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cca237af807c92dd
  have hBridge2 : q11EdgeS000G022082P00AtanP1 = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae303d32fccea41c
  have hBridge3 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge10 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25384646122800577369 : Int) * (25384646122800577369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (644380258779814385295334550159754962161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00AtanP1 * (q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (644380258779814385295334550159754962161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (644380258779814385295334550159754962161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (644380258779814385295334550159754962161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P00AtanP1 * (q11EdgeS000G022082P00AtanDown ^ 2)) = q11EdgeS000G022082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00AtanDown ^ 2) 1 q11EdgeS000G022082P00AtanP1 q11EdgeS000G022082P00AtanP2 q11EdgeS000G022082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9daf751143de8fe : q11EdgeS000G022082P00AtanP3 = N3.frac (16357364837644247939776510964293529502832180546933547934409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanP3_exact : (q11EdgeS000G022082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P00AtanP3 = N3.frac (16357364837644247939776510964293529502832180546933547934409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b9daf751143de8fe
  have hBridge2 : q11EdgeS000G022082P00AtanP2 = N3.frac (644380258779814385295334550159754962161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cca237af807c92dd
  have hBridge3 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge10 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (644380258779814385295334550159754962161 : Int) * (25384646122800577369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (16357364837644247939776510964293529502832180546933547934409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00AtanP2 * (q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (16357364837644247939776510964293529502832180546933547934409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16357364837644247939776510964293529502832180546933547934409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (16357364837644247939776510964293529502832180546933547934409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P00AtanP2 * (q11EdgeS000G022082P00AtanDown ^ 2)) = q11EdgeS000G022082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00AtanDown ^ 2) 2 q11EdgeS000G022082P00AtanP2 q11EdgeS000G022082P00AtanP3 q11EdgeS000G022082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97da3ffa6a28a8bd : q11EdgeS000G022082P00AtanP4 = N3.frac (415225917905140554185548642770054173759555266730621791715693573035062541789921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanP4_exact : (q11EdgeS000G022082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P00AtanP4 = N3.frac (415225917905140554185548642770054173759555266730621791715693573035062541789921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_97da3ffa6a28a8bd
  have hBridge2 : q11EdgeS000G022082P00AtanP3 = N3.frac (16357364837644247939776510964293529502832180546933547934409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b9daf751143de8fe
  have hBridge3 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge10 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16357364837644247939776510964293529502832180546933547934409 : Int) * (25384646122800577369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (415225917905140554185548642770054173759555266730621791715693573035062541789921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00AtanP3 * (q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (415225917905140554185548642770054173759555266730621791715693573035062541789921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415225917905140554185548642770054173759555266730621791715693573035062541789921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (415225917905140554185548642770054173759555266730621791715693573035062541789921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P00AtanP3 * (q11EdgeS000G022082P00AtanDown ^ 2)) = q11EdgeS000G022082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00AtanDown ^ 2) 3 q11EdgeS000G022082P00AtanP3 q11EdgeS000G022082P00AtanP4 q11EdgeS000G022082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47e80511c408db7b : q11EdgeS000G022082P00AtanP5 = N3.frac (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanP5_exact : (q11EdgeS000G022082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P00AtanP5 = N3.frac (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47e80511c408db7b
  have hBridge2 : q11EdgeS000G022082P00AtanP4 = N3.frac (415225917905140554185548642770054173759555266730621791715693573035062541789921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_97da3ffa6a28a8bd
  have hBridge3 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge10 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (415225917905140554185548642770054173759555266730621791715693573035062541789921 : Int) * (25384646122800577369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00AtanP4 * (q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P00AtanP4 * (q11EdgeS000G022082P00AtanDown ^ 2)) = q11EdgeS000G022082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00AtanDown ^ 2) 4 q11EdgeS000G022082P00AtanP4 q11EdgeS000G022082P00AtanP5 q11EdgeS000G022082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b2428d8b23f3989 : q11EdgeS000G022082P00AtanP6 = N3.frac (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanP6_exact : (q11EdgeS000G022082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P00AtanP6 = N3.frac (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7b2428d8b23f3989
  have hBridge2 : q11EdgeS000G022082P00AtanP5 = N3.frac (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47e80511c408db7b
  have hBridge3 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5038317787 : Int) * (5038317787 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25384646122800577369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P00AtanDown ^ 2) = (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanDown) := pow_two q11EdgeS000G022082P00AtanDown
  have hBridge10 : (q11EdgeS000G022082P00AtanDown ^ 2) = N3.frac (25384646122800577369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10540362987037037005568225639580287489905779604474047677773767011030640078185600765792989504897849 : Int) * (25384646122800577369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P00AtanP5 * (q11EdgeS000G022082P00AtanDown ^ 2)) = N3.frac (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P00AtanP5 * (q11EdgeS000G022082P00AtanDown ^ 2)) = q11EdgeS000G022082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P00AtanDown ^ 2) 5 q11EdgeS000G022082P00AtanP5 q11EdgeS000G022082P00AtanP6 q11EdgeS000G022082P00AtanP5_exact hBridge19
def q11EdgeS000G022082P00AtanSeries : QI := ⟨((42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Rat) / (45045 * 2 ^ 494)), ((42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G022082P00AtanShifted : QI := ⟨((42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Rat) / (45045 * 2 ^ 494)), ((42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G022082P00AtanPositive : QI := ⟨((68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313 : Rat) / (859165191650390625 * 2 ^ 494)), ((68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G022082P00AtanValue : QI := ⟨((426739452873 : Rat) / 274877906944), ((853478905747 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_03285704104d35d5 : q11EdgeS000G022082P00AtanSeries.lo = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22cf9be9c9ecbfa4 : q11EdgeS000G022082P00AtanSeries.hi = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanSeries_exact : atser q11EdgeS000G022082P00AtanRatio = q11EdgeS000G022082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P00AtanRatio q11EdgeS000G022082P00AtanDown q11EdgeS000G022082P00AtanUp q11EdgeS000G022082P00AtanH0 q11EdgeS000G022082P00AtanP6 q11EdgeS000G022082P00AtanSeries
    q11EdgeS000G022082P00AtanDown_exact q11EdgeS000G022082P00AtanUp_exact q11EdgeS000G022082P00AtanH0_exact q11EdgeS000G022082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P00AtanDown = N3.frac (5038317787) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G022082P00AtanUp = N3.frac (20153271149) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P00AtanH0 = N3.frac (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a78dea33e2637d4
  have hBridge7 : q11EdgeS000G022082P00AtanP6 = N3.frac (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7b2428d8b23f3989
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5038317787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5038317787 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5038317787 : Int) * (8532041569083146820559480462620227904830130019358108008140409816136911708672938458698474946355506521500377674921183453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (42987136796935007907957327706298482878899387290054609900080967570112001889055428002016891191996819332669850766773102414339978511 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanH0) = N3.frac (42987136796935007907957327706298482878899387290054609900080967570112001889055428002016891191996819332669850766773102414339978511) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5038317787 : Int) * (267563384431800433762235043579666162970815391205031211326886654068543151054801791087807023845054819360467310566179281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1348069358932659013858584148942152180417899947401672115918408900526456875136435675797156207062072828373914415457634112093171147 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanP6) = N3.frac (1348069358932659013858584148942152180417899947401672115918408900526456875136435675797156207062072828373914415457634112093171147) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1348069358932659013858584148942152180417899947401672115918408900526456875136435675797156207062072828373914415457634112093171147 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1348069358932659013858584148942152180417899947401672115918408900526456875136435675797156207062072828373914415457634112093171147 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanP6) / (13 : Rat)) = N3.frac (1348069358932659013858584148942152180417899947401672115918408900526456875136435675797156207062072828373914415457634112093171147) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((42987136796935007907957327706298482878899387290054609900080967570112001889055428002016891191996819332669850766773102414339978511 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1348069358932659013858584148942152180417899947401672115918408900526456875136435675797156207062072828373914415457634112093171147 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanH0) - ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanP6) / (13 : Rat))) = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((42987136796935007907957327706298482878899387290054609900080967570112001889055428002016891191996819332669850766773102414339978511 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1348069358932659013858584148942152180417899947401672115918408900526456875136435675797156207062072828373914415457634112093171147 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42224210912910682124126280974470904028728762463588609949006261506786427248939432271969281989188889558406713055121831204333512287358893211589288558448803 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanH0) + ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanP6) / (13 : Rat))) = N3.frac (42224210912910682124126280974470904028728762463588609949006261506786427248939432271969281989188889558406713055121831204333512287358893211589288558448803) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20153271149 : Int) * 274877906944 - (5038317787 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G022082P00AtanUp - q11EdgeS000G022082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((42224210912910682124126280974470904028728762463588609949006261506786427248939432271969281989188889558406713055121831204333512287358893211589288558448803 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanH0) + ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P00AtanUp - q11EdgeS000G022082P00AtanDown)) = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P00AtanSeries.lo = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03285704104d35d5
  have hBridge52 : q11EdgeS000G022082P00AtanSeries.hi = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22cf9be9c9ecbfa4
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanH0) - ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanP6) / (13 : Rat))) = q11EdgeS000G022082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanH0) + ((q11EdgeS000G022082P00AtanDown * q11EdgeS000G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P00AtanUp - q11EdgeS000G022082P00AtanDown)) = q11EdgeS000G022082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e191869ad5622c8a : q11EdgeS000G022082P00AtanShifted.lo = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_313dbda2c6e0d1be : q11EdgeS000G022082P00AtanShifted.hi = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanShifted_exact : atanS q11EdgeS000G022082P00AtanReduced = q11EdgeS000G022082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P00AtanReduced q11EdgeS000G022082P00AtanRatio q11EdgeS000G022082P00AtanIndex q11EdgeS000G022082P00AtanSeries q11EdgeS000G022082P00AtanShifted
    q11EdgeS000G022082P00AtanIndex_exact q11EdgeS000G022082P00AtanRatio_exact q11EdgeS000G022082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P00AtanSeries.lo = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03285704104d35d5
  have hBridge5 : q11EdgeS000G022082P00AtanSeries.hi = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22cf9be9c9ecbfa4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P00AtanSeries.lo) = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P00AtanSeries.hi) = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P00AtanShifted.lo = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e191869ad5622c8a
  have hBridge17 : q11EdgeS000G022082P00AtanShifted.hi = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_313dbda2c6e0d1be
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P00AtanSeries.lo) = q11EdgeS000G022082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P00AtanSeries.hi) = q11EdgeS000G022082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3e66b7987240611e : q11EdgeS000G022082P00AtanPositive.lo = N3.frac (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cab1ad11ffc1aea : q11EdgeS000G022082P00AtanPositive.hi = N3.frac (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P00AtanPositive_exact : atanP q11EdgeS000G022082P00AtanMagnitude = q11EdgeS000G022082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P00AtanMagnitude q11EdgeS000G022082P00AtanReduced q11EdgeS000G022082P00AtanShifted q11EdgeS000G022082P00AtanPositive
    q11EdgeS000G022082P00AtanReduced_exact q11EdgeS000G022082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P00AtanMagnitude = N3.frac (3593801318724043511997) (65871838550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt7 : (1 : Int) * 65871838550000000000 < (3593801318724043511997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3527929480174043511996 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P00AtanShifted.lo = N3.frac (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e191869ad5622c8a
  have hBridge24 : q11EdgeS000G022082P00AtanShifted.hi = N3.frac (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_313dbda2c6e0d1be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (42224210915006070945623600167097738648012932975586035554904516996410729714353313662885634594387499214688407763005642262621784926399921443932389177938083 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P00AtanShifted.hi) = N3.frac (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (42224210912910682124116938853813500701762722475436440834395965460150933661176117698288633643044194059173438762606891039632881060459771807192482882400093 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P00AtanShifted.lo) = N3.frac (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P00AtanPositive.lo = N3.frac (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e66b7987240611e
  have hBridge46 : q11EdgeS000G022082P00AtanPositive.hi = N3.frac (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cab1ad11ffc1aea
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P00AtanShifted.hi) = q11EdgeS000G022082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P00AtanShifted.lo) = q11EdgeS000G022082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P00AtanValue_exact : atanI q11EdgeS000G022082P00AtanArgument = q11EdgeS000G022082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P00AtanArgument q11EdgeS000G022082P00AtanMagnitude q11EdgeS000G022082P00AtanPositive q11EdgeS000G022082P00AtanValue
    q11EdgeS000G022082P00AtanMagnitude_exact q11EdgeS000G022082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P00AtanArgument = N3.frac (3593801318724043511997) (65871838550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt7 : (0 : Int) * 65871838550000000000 ≤ (3593801318724043511997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593801318724043511997 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P00AtanPositive.lo = N3.frac (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e66b7987240611e
  have hBridge10 : q11EdgeS000G022082P00AtanPositive.hi = N3.frac (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cab1ad11ffc1aea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706957811492 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33167775291308634478048516757765801516397215881095479531860385410090756260969397007206593328609673912896027937571097257839558749464688358373290618011384978296052645888 rfl
  have hInt13 : (68220907534970218169453673323380866436905115970635938436795453482555116665401579276222401518511198033430191923125436854152231788428940171497870925783548393677130102313 : Int) * 1099511627776 < ((1706957811492 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10775713286498824916508997997244566059367035161511903433905466229385765606260709979768153050295012287383473347542578157262145645683293145258534687588615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P00AtanPositive.lo) = N3.frac (1706957811492) 1099511627776 := root129_rdn_cert (1706957811492 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706957811494 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33167775533086436229963378317425430866403129036450808635231315775563993202183331705212167312706441508230211860512673066183126928483323990247986654506226466087675887615 rfl
  have hInt17 : (68220907535010184539712504026792445503787766262995996887843154276042151765448784617118548947018172717602030243192849064278631275940097950519254735683825769151832197591 : Int) * 1099511627776 ≤ (1706957811494 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10775713044721023164594136437584936709361122006156574330534535863912528665046775281762579066198244692049289424601002348918577466664657513383838651093773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G022082P00AtanPositive.hi) = N3.frac (1706957811494) 1099511627776 := root129_rup_cert (1706957811494 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P00AtanValue.lo = N3.frac (426739452873) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G022082P00AtanValue.hi = N3.frac (853478905747) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706957811492 : Int) * 274877906944 = (426739452873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P00AtanPositive.lo) = q11EdgeS000G022082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706957811494 : Int) * 549755813888 = (853478905747 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P00AtanPositive.hi) = q11EdgeS000G022082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P00 : EV := ⟨⟨((-120456542581 : Rat) / 274877906944), ((-30114135645 : Rat) / 68719476736)⟩, ⟨((1689410625161 : Rat) / 2199023255552), ((1689410625163 : Rat) / 2199023255552)⟩, ⟨((426739452873 : Rat) / 274877906944), ((853478905747 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G022082P00AtU_exact : edge q11EdgeS000G022082P00U q11EdgeS000G022082Y = q11EdgeS000G022082P00 := by
  refine q11Edge082_exact q11EdgeS000G022082P00U q11EdgeS000G022082Y q11EdgeS000G022082P00LogArgument q11EdgeS000G022082P00AtanArgument q11EdgeS000G022082P00LogValue q11EdgeS000G022082P00AtanValue q11EdgeS000G022082P00
    q11EdgeS000G022082P00LogArgument_exact q11EdgeS000G022082P00AtanArgument_exact q11EdgeS000G022082P00LogValue_exact q11EdgeS000G022082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P00U = N3.frac (10781403956172130535991) (5001489364887230045000) := rfl
  have hBridge5 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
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
  have hInt17 : 0 < (5001489364887230045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001489364887230044999 rfl
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (10781403956172130535991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781403956172130535991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P00LogValue.lo = N3.frac (1689410625161) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G022082P00LogValue.hi = N3.frac (1689410625163) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689410625161 : Int) * (2199023255552 : Int) = (1689410625161 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.lo) = N3.frac (1689410625161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689410625163 : Int) * (2199023255552 : Int) = (1689410625163 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.hi) = N3.frac (1689410625163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P00AtanValue.lo = N3.frac (426739452873) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G022082P00AtanValue.hi = N3.frac (853478905747) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689410625161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509612630391 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509612630391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781403956172130535991 : Int) * (-509612630391 : Int) * (10998391425783021450907447459840000 : Int) = (-5494339629412813122012986205902481 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5494339629412813122012986205902481) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148123325348246377130360832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (426739452873 : Int) * (2148123325348246377130360832 : Int) = (131766151605776201503828125 : Int) * 1000297872977446009 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.lo) = N3.frac (131766151605776201503828125) (2148123325348246377130360832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148123325348246377130360832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5494339629412813122012986205902481 : Int) * 2148123325348246377130360832 + (131766151605776201503828125 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (-4819696933191238970313386205902481 : Int) * 10998391425783021450907447459840000 * 2148123325348246377130360832 := rfl
  have hBridge57 : ((q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.lo)) = N3.frac (-4819696933191238970313386205902481) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689410625163 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509612630389 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509612630389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781403956172130535991 : Int) * (-509612630389 : Int) * (10998391425783021450907447459840000 : Int) = (-5494339629391250314100641944830499 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5494339629391250314100641944830499) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (853478905747 : Int) * (4296246650696492754260721664 : Int) = (263532303211861177250859375 : Int) * 1000297872977446009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.hi) = N3.frac (263532303211861177250859375) (4296246650696492754260721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5494339629391250314100641944830499 : Int) * 4296246650696492754260721664 + (263532303211861177250859375 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (-4819696933168885700338441944830499 : Int) * 10998391425783021450907447459840000 * 4296246650696492754260721664 := rfl
  have hBridge77 : ((q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.hi)) = N3.frac (-4819696933168885700338441944830499) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-481826170324 : Int) * 10998391425783021450907447459840000 ≤ (-4819696933191238970313386205902481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9257016120799976050567406361247744 rfl
  have hInt80 : (-4819696933191238970313386205902481 : Int) * 1099511627776 < ((-481826170324 : Int)+1) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1741375304983045400340041098592255 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.lo))) = N3.frac (-481826170324) 1099511627776 := root129_rdn_cert (-481826170324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-481826170320 : Int)-1) * 10998391425783021450907447459840000 < (-4819696933168885700338441944830499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839522099718262923969503508299775 rfl
  have hInt84 : (-4819696933168885700338441944830499 : Int) * 1099511627776 ≤ (-481826170320 : Int) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10158869326064758526937943951540224 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.hi))) = N3.frac (-481826170320) 1099511627776 := root129_rup_cert (-481826170320 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P00.g.lo = N3.frac (-120456542581) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-481826170324 : Int) * 274877906944 = (-120456542581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.lo))) = q11EdgeS000G022082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P00.g.hi = N3.frac (-30114135645) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-481826170320 : Int) * 68719476736 = (-30114135645 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P00AtanValue.hi))) = q11EdgeS000G022082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P00.l.lo = N3.frac (1689410625161) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689410625161 : Int) * 2199023255552 = (1689410625161 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.lo) = q11EdgeS000G022082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P00.l.hi = N3.frac (1689410625163) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689410625163 : Int) * 2199023255552 = (1689410625163 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P00LogValue.hi) = q11EdgeS000G022082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P00.a.lo = N3.frac (426739452873) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426739452873 : Int) * 274877906944 = (426739452873 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G022082P00AtanValue.lo = q11EdgeS000G022082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P00.a.hi = N3.frac (853478905747) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853478905747 : Int) * 549755813888 = (853478905747 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G022082P00AtanValue.hi = q11EdgeS000G022082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P00_exact : edge (q11EdgeS000G022082X - pinnedEdge 0) q11EdgeS000G022082Y = q11EdgeS000G022082P00 := by
  rw [q11EdgeS000G022082P00U_exact]
  exact q11EdgeS000G022082P00AtU_exact

end Li2Lean.P0.Q11Data
end
