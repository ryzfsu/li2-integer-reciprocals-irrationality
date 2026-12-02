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
def q11EdgeS000G022082F00U : Rat := ((14532520979837553069741 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082F00LogArgument : Rat := ((211233217921444248950697860337510572409807081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082F00AtanArgument : Rat := ((692024808563693003321 : Rat) / 9410262650000000000)
theorem q11EdgeS000G022082F00U_exact : q11EdgeS000G022082X + frequencyEdge 0 = q11EdgeS000G022082F00U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 2 + (1 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (14532520979837553069741 : Int) * 5001489364887230045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G022082X + frequencyEdge 0) = N3.frac (14532520979837553069741) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082F00U = N3.frac (14532520979837553069741) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532520979837553069741 : Int) * 5001489364887230045000 = (14532520979837553069741 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X + frequencyEdge 0) = q11EdgeS000G022082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082F00LogArgument_exact : q11EdgeS000G022082F00U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082F00LogArgument := by
  have hBridge1 : q11EdgeS000G022082F00U = N3.frac (14532520979837553069741) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532520979837553069741 : Int) * (14532520979837553069741 : Int) * (25014895867080067763764659912750702025000000 : Int) = (211194166029418633555775360337510572409807081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082F00U * q11EdgeS000G022082F00U) = N3.frac (211194166029418633555775360337510572409807081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00U ^ 2) = (q11EdgeS000G022082F00U * q11EdgeS000G022082F00U) := pow_two q11EdgeS000G022082F00U
  have hBridge8 : (q11EdgeS000G022082F00U ^ 2) = N3.frac (211194166029418633555775360337510572409807081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211194166029418633555775360337510572409807081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (211233217921444248950697860337510572409807081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082F00U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (211233217921444248950697860337510572409807081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082F00LogArgument = N3.frac (211233217921444248950697860337510572409807081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211233217921444248950697860337510572409807081 : Int) * 25014895867080067763764659912750702025000000 = (211233217921444248950697860337510572409807081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082F00U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082F00AtanArgument_exact : q11EdgeS000G022082F00U / q11EdgeS000G022082Y = q11EdgeS000G022082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G022082F00U = N3.frac (14532520979837553069741) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9410262650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532520979837553069741 : Int) * 1000297872977446009 * (9410262650000000000 : Int) = (692024808563693003321 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082F00U / q11EdgeS000G022082Y) = N3.frac (692024808563693003321) (9410262650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082F00AtanArgument = N3.frac (692024808563693003321) (9410262650000000000) := rfl
  have hInt10 : (9410262650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9410262650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (692024808563693003321 : Int) * 9410262650000000000 = (692024808563693003321 : Int) * 9410262650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082F00U / q11EdgeS000G022082Y) = q11EdgeS000G022082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082F00LogK : Int := 3
def q11EdgeS000G022082F00LogDown : Rat := ((580287692659 : Rat) / 549755813888)
def q11EdgeS000G022082F00LogUp : Rat := ((1160575385319 : Rat) / 1099511627776)
def q11EdgeS000G022082F00LogY : Rat := ((30531878771 : Rat) / 1130043506547)
theorem q11EdgeS000G022082F00LogK_exact : logRed q11EdgeS000G022082F00LogArgument = q11EdgeS000G022082F00LogK := by
  have hBridge1 : q11EdgeS000G022082F00LogArgument = N3.frac (211233217921444248950697860337510572409807081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3102729140446570089798507245067876952567321 : Int) * 211233217921444248950697860337510572409807081 + (-26200367339433143776503358676265052084398371 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082F00LogArgument.num = (211233217921444248950697860337510572409807081 : Int) ∧ q11EdgeS000G022082F00LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (3102729140446570089798507245067876952567321) (-26200367339433143776503358676265052084398371) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211233217921444248950697860337510572409807081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211233217921444248950697860337510572409807081 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211233217921444248950697860337510572409807081 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200119166936640542110117279302005616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211233217921444248950697860337510572409807081 : Int) * 1 * (200119166936640542110117279302005616200000000 : Int) = (211233217921444248950697860337510572409807081 : Int) * 25014895867080067763764659912750702025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082F00LogArgument / pow2z (3 : Int)) = N3.frac (211233217921444248950697860337510572409807081) (200119166936640542110117279302005616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200119166936640542110117279302005616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200119166936640542110117279302005616199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211233217921444248950697860337510572409807081 : Int) * 3 ≤ (4 : Int) * 200119166936640542110117279302005616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166777013982229421588375536195490747570578757 rfl
  have hBridge42 : (q11EdgeS000G022082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200119166936640542110117279302005616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200119166936640542110117279302005616199999999 rfl
  have hInt45 : (2 : Int) * 200119166936640542110117279302005616200000000 ≤ (211233217921444248950697860337510572409807081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233461319891051662631859022408520484829421243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G022082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211233217921444248950697860337510572409807081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G022082F00LogDown_exact : rdn (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK) = q11EdgeS000G022082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogArgument = N3.frac (211233217921444248950697860337510572409807081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200119166936640542110117279302005616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211233217921444248950697860337510572409807081 : Int) * 1 * (200119166936640542110117279302005616200000000 : Int) = (211233217921444248950697860337510572409807081 : Int) * 25014895867080067763764659912750702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK) = N3.frac (211233217921444248950697860337510572409807081) (200119166936640542110117279302005616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200119166936640542110117279302005616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160575385318 : Int) * 200119166936640542110117279302005616200000000 ≤ (211233217921444248950697860337510572409807081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160938608705818178761564110401475624841081856 rfl
  have hInt18 : (211233217921444248950697860337510572409807081 : Int) * 1099511627776 < ((1160575385318 : Int)+1) * 200119166936640542110117279302005616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39180558230822363348553168900529991358918143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK)) = N3.frac (1160575385318) 1099511627776 := root129_rdn_cert (1160575385318 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F00LogDown = N3.frac (580287692659) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160575385318 : Int) * 549755813888 = (580287692659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK)) = q11EdgeS000G022082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F00LogUp_exact : rup (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK) = q11EdgeS000G022082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogArgument = N3.frac (211233217921444248950697860337510572409807081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200119166936640542110117279302005616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211233217921444248950697860337510572409807081 : Int) * 1 * (200119166936640542110117279302005616200000000 : Int) = (211233217921444248950697860337510572409807081 : Int) * 25014895867080067763764659912750702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK) = N3.frac (211233217921444248950697860337510572409807081) (200119166936640542110117279302005616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200119166936640542110117279302005616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160575385319 : Int)-1) * 200119166936640542110117279302005616200000000 < (211233217921444248950697860337510572409807081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160938608705818178761564110401475624841081855 rfl
  have hInt18 : (211233217921444248950697860337510572409807081 : Int) * 1099511627776 ≤ (1160575385319 : Int) * 200119166936640542110117279302005616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39180558230822363348553168900529991358918144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK)) = N3.frac (1160575385319) 1099511627776 := root129_rup_cert (1160575385319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F00LogUp = N3.frac (1160575385319) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160575385319 : Int) * 1099511627776 = (1160575385319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082F00LogArgument / pow2z q11EdgeS000G022082F00LogK)) = q11EdgeS000G022082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F00LogY_exact : logCoordinate q11EdgeS000G022082F00LogDown = q11EdgeS000G022082F00LogY := by
  have hBridge1 : q11EdgeS000G022082F00LogDown = N3.frac (580287692659) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580287692659 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30531878771 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082F00LogDown - (1 : Rat)) = N3.frac (30531878771) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580287692659 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1130043506547 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082F00LogDown + (1 : Rat)) = N3.frac (1130043506547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30531878771 : Int) * 549755813888 * (1130043506547 : Int) = (30531878771 : Int) * 549755813888 * (1130043506547 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082F00LogDown - (1 : Rat)) / (q11EdgeS000G022082F00LogDown + (1 : Rat))) = N3.frac (30531878771) (1130043506547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082F00LogDown = ((q11EdgeS000G022082F00LogDown - (1 : Rat)) / (q11EdgeS000G022082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082F00LogDown = N3.frac (30531878771) (1130043506547) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt23 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30531878771 : Int) * 1130043506547 = (30531878771 : Int) * 1130043506547 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082F00LogDown = q11EdgeS000G022082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082F00LogH0 : Rat := ((435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636 : Rat) / 435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955)
def q11EdgeS000G022082F00LogH1 : Rat := ((113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641 : Rat) / 341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995)
def q11EdgeS000G022082F00LogH2 : Rat := ((53476992500571077912361161753919082661584632881315953099349775809581327136 : Rat) / 267245535847110257388716473394336565797959711852868127657235768199055585555)
def q11EdgeS000G022082F00LogH3 : Rat := ((5982720903693243052533178409129023350368992257805 : Rat) / 41855267976742917859950580671197667641033452960479)
def q11EdgeS000G022082F00LogH4 : Rat := ((520569309413741456101084 : Rat) / 4682327197859811983498433)
def q11EdgeS000G022082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F00LogP1 : Rat := ((932195621287040470441 : Rat) / 1276998326689039631863209)
def q11EdgeS000G022082F00LogP2 : Rat := ((868988676346731380272152509392990594734481 : Rat) / 1630724726366607189348723922254454583416887777681)
def q11EdgeS000G022082F00LogP3 : Rat := ((810067439038444188819454022126283123413531537568174803723976121 : Rat) / 2082432746860599408223764727748077136087997754697673722004434557395238329)
def q11EdgeS000G022082F00LogP4 : Rat := ((755141319618844262260923307680416951576194602321828495322783993475419085482890339361 : Rat) / 2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761)
def q11EdgeS000G022082F00LogP5 : Rat := ((703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201 : Rat) / 3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049)
def q11EdgeS000G022082F00LogP6 : Rat := ((656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641 : Rat) / 4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241)
theorem q11EdgeS000G022082F00LogH6_exact : hsum (q11EdgeS000G022082F00LogY ^ 2) 6 0 = q11EdgeS000G022082F00LogH6 := by
  have hBridge1 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt2 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge6 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge8 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082F00LogH5_exact : hsum (q11EdgeS000G022082F00LogY ^ 2) 5 1 = q11EdgeS000G022082F00LogH5 := by
  have hBridge1 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt2 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge6 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge8 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (932195621287040470441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1276998326689039631863209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH6)) = q11EdgeS000G022082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 5 0 q11EdgeS000G022082F00LogH6 q11EdgeS000G022082F00LogH5 q11EdgeS000G022082F00LogH6_exact hBridge32
theorem q11EdgeS000G022082F00LogH4_exact : hsum (q11EdgeS000G022082F00LogY ^ 2) 4 2 = q11EdgeS000G022082F00LogH4 := by
  have hBridge1 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt2 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge6 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge8 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogH4 = N3.frac (520569309413741456101084) (4682327197859811983498433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14046981593579435950495299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (932195621287040470441 : Int) * (1 : Int) * (14046981593579435950495299 : Int) = (932195621287040470441 : Int) * 1276998326689039631863209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH5) = N3.frac (932195621287040470441) (14046981593579435950495299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14046981593579435950495299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4682327197859811983498433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14046981593579435950495299 + (932195621287040470441 : Int) * 9) * (4682327197859811983498433 : Int) = (520569309413741456101084 : Int) * 9 * 14046981593579435950495299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH5)) = N3.frac (520569309413741456101084) (4682327197859811983498433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4682327197859811983498433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4682327197859811983498433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (520569309413741456101084 : Int) * 4682327197859811983498433 = (520569309413741456101084 : Int) * 4682327197859811983498433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH5)) = q11EdgeS000G022082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 4 1 q11EdgeS000G022082F00LogH5 q11EdgeS000G022082F00LogH4 q11EdgeS000G022082F00LogH5_exact hBridge32
theorem q11EdgeS000G022082F00LogH3_exact : hsum (q11EdgeS000G022082F00LogY ^ 2) 3 3 = q11EdgeS000G022082F00LogH3 := by
  have hBridge1 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt2 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge6 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge8 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogH3 = N3.frac (5982720903693243052533178409129023350368992257805) (41855267976742917859950580671197667641033452960479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F00LogH4 = N3.frac (520569309413741456101084) (4682327197859811983498433) := rfl
  have hInt19 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4682327197859811983498433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5979323996677559694278654381599666805861921851497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (932195621287040470441 : Int) * (520569309413741456101084 : Int) * (5979323996677559694278654381599666805861921851497 : Int) = (485272430811908322074861075622363501010058044 : Int) * 1276998326689039631863209 * 4682327197859811983498433 := rfl
  have hBridge23 : ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH4) = N3.frac (485272430811908322074861075622363501010058044) (5979323996677559694278654381599666805861921851497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5979323996677559694278654381599666805861921851497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41855267976742917859950580671197667641033452960479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5979323996677559694278654381599666805861921851497 + (485272430811908322074861075622363501010058044 : Int) * 7) * (41855267976742917859950580671197667641033452960479 : Int) = (5982720903693243052533178409129023350368992257805 : Int) * 7 * 5979323996677559694278654381599666805861921851497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH4)) = N3.frac (5982720903693243052533178409129023350368992257805) (41855267976742917859950580671197667641033452960479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41855267976742917859950580671197667641033452960479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41855267976742917859950580671197667641033452960479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5982720903693243052533178409129023350368992257805 : Int) * 41855267976742917859950580671197667641033452960479 = (5982720903693243052533178409129023350368992257805 : Int) * 41855267976742917859950580671197667641033452960479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH4)) = q11EdgeS000G022082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 3 2 q11EdgeS000G022082F00LogH4 q11EdgeS000G022082F00LogH3 q11EdgeS000G022082F00LogH4_exact hBridge32
theorem q11EdgeS000G022082F00LogH2_exact : hsum (q11EdgeS000G022082F00LogY ^ 2) 2 4 = q11EdgeS000G022082F00LogH2 := by
  have hBridge1 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt2 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge6 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge8 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogH2 = N3.frac (53476992500571077912361161753919082661584632881315953099349775809581327136) (267245535847110257388716473394336565797959711852868127657235768199055585555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F00LogH3 = N3.frac (5982720903693243052533178409129023350368992257805) (41855267976742917859950580671197667641033452960479) := rfl
  have hInt19 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41855267976742917859950580671197667641033452960479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53449107169422051477743294678867313159591942370573625531447153639811117111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (932195621287040470441 : Int) * (5982720903693243052533178409129023350368992257805 : Int) * (53449107169422051477743294678867313159591942370573625531447153639811117111 : Int) = (5577066229805286923573415010353900398538102148465513580524433954042005 : Int) * 1276998326689039631863209 * 41855267976742917859950580671197667641033452960479 := rfl
  have hBridge23 : ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH3) = N3.frac (5577066229805286923573415010353900398538102148465513580524433954042005) (53449107169422051477743294678867313159591942370573625531447153639811117111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53449107169422051477743294678867313159591942370573625531447153639811117111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (267245535847110257388716473394336565797959711852868127657235768199055585555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53449107169422051477743294678867313159591942370573625531447153639811117111 + (5577066229805286923573415010353900398538102148465513580524433954042005 : Int) * 5) * (267245535847110257388716473394336565797959711852868127657235768199055585555 : Int) = (53476992500571077912361161753919082661584632881315953099349775809581327136 : Int) * 5 * 53449107169422051477743294678867313159591942370573625531447153639811117111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH3)) = N3.frac (53476992500571077912361161753919082661584632881315953099349775809581327136) (267245535847110257388716473394336565797959711852868127657235768199055585555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (267245535847110257388716473394336565797959711852868127657235768199055585555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (267245535847110257388716473394336565797959711852868127657235768199055585555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53476992500571077912361161753919082661584632881315953099349775809581327136 : Int) * 267245535847110257388716473394336565797959711852868127657235768199055585555 = (53476992500571077912361161753919082661584632881315953099349775809581327136 : Int) * 267245535847110257388716473394336565797959711852868127657235768199055585555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH3)) = q11EdgeS000G022082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 2 3 q11EdgeS000G022082F00LogH3 q11EdgeS000G022082F00LogH2 q11EdgeS000G022082F00LogH3_exact hBridge32
theorem q11EdgeS000G022082F00LogH1_exact : hsum (q11EdgeS000G022082F00LogY ^ 2) 1 5 = q11EdgeS000G022082F00LogH1 := by
  have hBridge1 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt2 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge6 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge8 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogH1 = N3.frac (113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641) (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F00LogH2 = N3.frac (53476992500571077912361161753919082661584632881315953099349775809581327136) (267245535847110257388716473394336565797959711852868127657235768199055585555) := rfl
  have hInt19 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (267245535847110257388716473394336565797959711852868127657235768199055585555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (932195621287040470441 : Int) * (53476992500571077912361161753919082661584632881315953099349775809581327136 : Int) * (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) = (49851018248632259914286647922598660484408449855483763617444447453819094659137777232366559186976 : Int) * 1276998326689039631863209 * 267245535847110257388716473394336565797959711852868127657235768199055585555 := rfl
  have hBridge23 : ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH2) = N3.frac (49851018248632259914286647922598660484408449855483763617444447453819094659137777232366559186976) (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 + (49851018248632259914286647922598660484408449855483763617444447453819094659137777232366559186976 : Int) * 3) * (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) = (113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641 : Int) * 3 * 341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH2)) = N3.frac (113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641) (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641 : Int) * 341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 = (113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641 : Int) * 341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH2)) = q11EdgeS000G022082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 1 4 q11EdgeS000G022082F00LogH2 q11EdgeS000G022082F00LogH1 q11EdgeS000G022082F00LogH2_exact hBridge32
theorem q11EdgeS000G022082F00LogH0_exact : hsum (q11EdgeS000G022082F00LogY ^ 2) 0 6 = q11EdgeS000G022082F00LogH0 := by
  have hBridge1 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt2 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge6 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge8 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F00LogH0 = N3.frac (435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636) (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F00LogH1 = N3.frac (113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641) (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995) := rfl
  have hInt19 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (932195621287040470441 : Int) * (113807218382207151013247267892481182982516058223535553880584765667094848875138606570780600944635641 : Int) * (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) = (106090590646751487993445179690341683200116942408202495295611267598349516186321635428211088051495885440472964387975587681 : Int) * 1276998326689039631863209 * 341272102091875556259998943733675752966094949321040210350901963658923089341438406380644703156345995 := rfl
  have hBridge23 : ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH1) = N3.frac (106090590646751487993445179690341683200116942408202495295611267598349516186321635428211088051495885440472964387975587681) (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 + (106090590646751487993445179690341683200116942408202495295611267598349516186321635428211088051495885440472964387975587681 : Int) * 1) * (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) = (435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636 : Int) * 1 * 435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH1)) = N3.frac (435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636) (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636 : Int) * 435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 = (435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636 : Int) * 435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F00LogY ^ 2) * q11EdgeS000G022082F00LogH1)) = q11EdgeS000G022082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 0 5 q11EdgeS000G022082F00LogH1 q11EdgeS000G022082F00LogH0 q11EdgeS000G022082F00LogH1_exact hBridge32
theorem q11EdgeS000G022082F00LogP0_exact : (q11EdgeS000G022082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F00LogP0 := by
  have hBridge1 : q11EdgeS000G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082F00LogP1_exact : (q11EdgeS000G022082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F00LogP1 := by
  have hBridge1 : q11EdgeS000G022082F00LogP1 = N3.frac (932195621287040470441) (1276998326689039631863209) := rfl
  have hBridge2 : q11EdgeS000G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt4 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge8 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge10 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (932195621287040470441 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1 * 1276998326689039631863209 := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogP0 * (q11EdgeS000G022082F00LogY ^ 2)) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (932195621287040470441 : Int) * 1276998326689039631863209 = (932195621287040470441 : Int) * 1276998326689039631863209 := rfl
  have hBridge19 : (q11EdgeS000G022082F00LogP0 * (q11EdgeS000G022082F00LogY ^ 2)) = q11EdgeS000G022082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 0 q11EdgeS000G022082F00LogP0 q11EdgeS000G022082F00LogP1 q11EdgeS000G022082F00LogP0_exact hBridge19
theorem q11EdgeS000G022082F00LogP2_exact : (q11EdgeS000G022082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F00LogP2 := by
  have hBridge1 : q11EdgeS000G022082F00LogP2 = N3.frac (868988676346731380272152509392990594734481) (1630724726366607189348723922254454583416887777681) := rfl
  have hBridge2 : q11EdgeS000G022082F00LogP1 = N3.frac (932195621287040470441) (1276998326689039631863209) := rfl
  have hBridge3 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt4 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge8 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge10 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge9.trans hBridge8
  have hInt11 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1630724726366607189348723922254454583416887777681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (932195621287040470441 : Int) * (932195621287040470441 : Int) * (1630724726366607189348723922254454583416887777681 : Int) = (868988676346731380272152509392990594734481 : Int) * 1276998326689039631863209 * 1276998326689039631863209 := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogP1 * (q11EdgeS000G022082F00LogY ^ 2)) = N3.frac (868988676346731380272152509392990594734481) (1630724726366607189348723922254454583416887777681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1630724726366607189348723922254454583416887777681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1630724726366607189348723922254454583416887777681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (868988676346731380272152509392990594734481 : Int) * 1630724726366607189348723922254454583416887777681 = (868988676346731380272152509392990594734481 : Int) * 1630724726366607189348723922254454583416887777681 := rfl
  have hBridge19 : (q11EdgeS000G022082F00LogP1 * (q11EdgeS000G022082F00LogY ^ 2)) = q11EdgeS000G022082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 1 q11EdgeS000G022082F00LogP1 q11EdgeS000G022082F00LogP2 q11EdgeS000G022082F00LogP1_exact hBridge19
theorem q11EdgeS000G022082F00LogP3_exact : (q11EdgeS000G022082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F00LogP3 := by
  have hBridge1 : q11EdgeS000G022082F00LogP3 = N3.frac (810067439038444188819454022126283123413531537568174803723976121) (2082432746860599408223764727748077136087997754697673722004434557395238329) := rfl
  have hBridge2 : q11EdgeS000G022082F00LogP2 = N3.frac (868988676346731380272152509392990594734481) (1630724726366607189348723922254454583416887777681) := rfl
  have hBridge3 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt4 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge8 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge10 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge9.trans hBridge8
  have hInt11 : (1630724726366607189348723922254454583416887777681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2082432746860599408223764727748077136087997754697673722004434557395238329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (868988676346731380272152509392990594734481 : Int) * (932195621287040470441 : Int) * (2082432746860599408223764727748077136087997754697673722004434557395238329 : Int) = (810067439038444188819454022126283123413531537568174803723976121 : Int) * 1630724726366607189348723922254454583416887777681 * 1276998326689039631863209 := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogP2 * (q11EdgeS000G022082F00LogY ^ 2)) = N3.frac (810067439038444188819454022126283123413531537568174803723976121) (2082432746860599408223764727748077136087997754697673722004434557395238329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2082432746860599408223764727748077136087997754697673722004434557395238329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2082432746860599408223764727748077136087997754697673722004434557395238329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (810067439038444188819454022126283123413531537568174803723976121 : Int) * 2082432746860599408223764727748077136087997754697673722004434557395238329 = (810067439038444188819454022126283123413531537568174803723976121 : Int) * 2082432746860599408223764727748077136087997754697673722004434557395238329 := rfl
  have hBridge19 : (q11EdgeS000G022082F00LogP2 * (q11EdgeS000G022082F00LogY ^ 2)) = q11EdgeS000G022082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 2 q11EdgeS000G022082F00LogP2 q11EdgeS000G022082F00LogP3 q11EdgeS000G022082F00LogP2_exact hBridge19
theorem q11EdgeS000G022082F00LogP4_exact : (q11EdgeS000G022082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F00LogP4 := by
  have hBridge1 : q11EdgeS000G022082F00LogP4 = N3.frac (755141319618844262260923307680416951576194602321828495322783993475419085482890339361) (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761) := rfl
  have hBridge2 : q11EdgeS000G022082F00LogP3 = N3.frac (810067439038444188819454022126283123413531537568174803723976121) (2082432746860599408223764727748077136087997754697673722004434557395238329) := rfl
  have hBridge3 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt4 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge8 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge10 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge9.trans hBridge8
  have hInt11 : (2082432746860599408223764727748077136087997754697673722004434557395238329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (810067439038444188819454022126283123413531537568174803723976121 : Int) * (932195621287040470441 : Int) * (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 : Int) = (755141319618844262260923307680416951576194602321828495322783993475419085482890339361 : Int) * 2082432746860599408223764727748077136087997754697673722004434557395238329 * 1276998326689039631863209 := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogP3 * (q11EdgeS000G022082F00LogY ^ 2)) = N3.frac (755141319618844262260923307680416951576194602321828495322783993475419085482890339361) (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (755141319618844262260923307680416951576194602321828495322783993475419085482890339361 : Int) * 2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 = (755141319618844262260923307680416951576194602321828495322783993475419085482890339361 : Int) * 2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 := rfl
  have hBridge19 : (q11EdgeS000G022082F00LogP3 * (q11EdgeS000G022082F00LogY ^ 2)) = q11EdgeS000G022082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 3 q11EdgeS000G022082F00LogP3 q11EdgeS000G022082F00LogP4 q11EdgeS000G022082F00LogP3_exact hBridge19
theorem q11EdgeS000G022082F00LogP5_exact : (q11EdgeS000G022082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F00LogP5 := by
  have hBridge1 : q11EdgeS000G022082F00LogP5 = N3.frac (703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201) (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049) := rfl
  have hBridge2 : q11EdgeS000G022082F00LogP4 = N3.frac (755141319618844262260923307680416951576194602321828495322783993475419085482890339361) (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761) := rfl
  have hBridge3 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt4 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge8 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge10 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge9.trans hBridge8
  have hInt11 : (2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (755141319618844262260923307680416951576194602321828495322783993475419085482890339361 : Int) * (932195621287040470441 : Int) * (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 : Int) = (703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201 : Int) * 2659263133183445892935056704418252620515025579124988652084950366173426670193026543225802881737761 * 1276998326689039631863209 := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogP4 * (q11EdgeS000G022082F00LogY ^ 2)) = N3.frac (703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201) (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201 : Int) * 3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 = (703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201 : Int) * 3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 := rfl
  have hBridge19 : (q11EdgeS000G022082F00LogP4 * (q11EdgeS000G022082F00LogY ^ 2)) = q11EdgeS000G022082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 4 q11EdgeS000G022082F00LogP4 q11EdgeS000G022082F00LogP5 q11EdgeS000G022082F00LogP4_exact hBridge19
theorem q11EdgeS000G022082F00LogP6_exact : (q11EdgeS000G022082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F00LogP6 := by
  have hBridge1 : q11EdgeS000G022082F00LogP6 = N3.frac (656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641) (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241) := rfl
  have hBridge2 : q11EdgeS000G022082F00LogP5 = N3.frac (703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201) (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049) := rfl
  have hBridge3 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hInt4 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge8 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge10 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge9.trans hBridge8
  have hInt11 : (3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (703939431601604129993438866684609358241106326391706971159940782427449328259984013642166974847595579328201 : Int) * (932195621287040470441 : Int) * (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 : Int) = (656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641 : Int) * 3395874571301113146505767921565771524613807140458422734779476226239256793859299708042476090653261784650811557948161935049 * 1276998326689039631863209 := rfl
  have hBridge15 : (q11EdgeS000G022082F00LogP5 * (q11EdgeS000G022082F00LogY ^ 2)) = N3.frac (656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641) (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641 : Int) * 4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 = (656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641 : Int) * 4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 := rfl
  have hBridge19 : (q11EdgeS000G022082F00LogP5 * (q11EdgeS000G022082F00LogY ^ 2)) = q11EdgeS000G022082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00LogY ^ 2) 5 q11EdgeS000G022082F00LogP5 q11EdgeS000G022082F00LogP6 q11EdgeS000G022082F00LogP5_exact hBridge19
def q11EdgeS000G022082F00LogPositive : QI := ⟨((146612408449 : Rat) / 68719476736), ((2345798535185 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082F00LogPositive_exact : logPos q11EdgeS000G022082F00LogArgument q11EdgeS000G022082F00LogK = q11EdgeS000G022082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082F00LogArgument q11EdgeS000G022082F00LogK q11EdgeS000G022082F00LogDown q11EdgeS000G022082F00LogUp q11EdgeS000G022082F00LogY q11EdgeS000G022082F00LogH0 q11EdgeS000G022082F00LogP6 q11EdgeS000G022082F00LogPositive
    q11EdgeS000G022082F00LogDown_exact q11EdgeS000G022082F00LogUp_exact q11EdgeS000G022082F00LogY_exact q11EdgeS000G022082F00LogH0_exact q11EdgeS000G022082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F00LogDown = N3.frac (580287692659) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082F00LogUp = N3.frac (1160575385319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082F00LogY = N3.frac (30531878771) (1130043506547) := rfl
  have hBridge7 : q11EdgeS000G022082F00LogH0 = N3.frac (435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636) (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955) := rfl
  have hBridge8 : q11EdgeS000G022082F00LogP6 = N3.frac (656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641) (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580287692659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580287692658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1130043506547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130043506546 rfl
  have hInt15 : (0 : Int) * 1130043506547 ≤ (30531878771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30531878771 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G022082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30531878771 : Int) * (435909993907622938622900328447297687341972033301239120125328393634969638061463117500879309388553424915627956234402090585636 : Int) * (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 : Int) = (13309151089054892134813166512568975652473751340825807739749232841027061015558339350424575560153515304580803663087258289429598745933356 : Int) * 1130043506547 * 435803903316976187134906883267607345658771916358830917630032782367371288545276795865451098300501929030187483270014114997955 := rfl
  have hBridge21 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0) = N3.frac (13309151089054892134813166512568975652473751340825807739749232841027061015558339350424575560153515304580803663087258289429598745933356) (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13309151089054892134813166512568975652473751340825807739749232841027061015558339350424575560153515304580803663087258289429598745933356 : Int) * (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 : Int) = (26618302178109784269626333025137951304947502681651615479498465682054122031116678700849151120307030609161607326174516578859197491866712 : Int) * 1 * 492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) = N3.frac (26618302178109784269626333025137951304947502681651615479498465682054122031116678700849151120307030609161607326174516578859197491866712) (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4900463211351593621464338916853748365099433285146203936387572530712600348548377901151161406650237070763588725190029459925153336422820832037412066539516541827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30531878771 : Int) * (656209255790303492164293061818160842384503731821584229462246951040950635645025328182667562134732711723634743375899749778206641 : Int) * (4900463211351593621464338916853748365099433285146203936387572530712600348548377901151161406650237070763588725190029459925153336422820832037412066539516541827 : Int) = (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211 : Int) * 1130043506547 * 4336526145197381294487410070359835381959713090209325866470729739986763997009879719433348259177727244948542646820162897440272738953283842710712241 := rfl
  have hBridge31 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) = N3.frac (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211) (4900463211351593621464338916853748365099433285146203936387572530712600348548377901151161406650237070763588725190029459925153336422820832037412066539516541827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1130043506547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30531878771 : Int) * (30531878771 : Int) * (1276998326689039631863209 : Int) = (932195621287040470441 : Int) * 1130043506547 * 1130043506547 := rfl
  have hBridge36 : (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) = N3.frac (932195621287040470441) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G022082F00LogY ^ 2) = (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogY) := pow_two q11EdgeS000G022082F00LogY
  have hBridge38 : (q11EdgeS000G022082F00LogY ^ 2) = N3.frac (932195621287040470441) (1276998326689039631863209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1276998326689039631863209 - (932195621287040470441 : Int) * 1) * (1276998326689039631863209 : Int) = (1276066131067752591392768 : Int) * 1 * 1276998326689039631863209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2)) = N3.frac (1276066131067752591392768) (1276998326689039631863209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4900463211351593621464338916853748365099433285146203936387572530712600348548377901151161406650237070763588725190029459925153336422820832037412066539516541827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1276998326689039631863209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4896885923697862357792447485730151387976249915856599575336896725792353593980044969581596402953810920290417044717497450408693094916331713963241274999731912704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1276066131067752591392768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211 : Int) * 1276998326689039631863209 * (4896885923697862357792447485730151387976249915856599575336896725792353593980044969581596402953810920290417044717497450408693094916331713963241274999731912704 : Int) = (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211 : Int) * 4900463211351593621464338916853748365099433285146203936387572530712600348548377901151161406650237070763588725190029459925153336422820832037412066539516541827 * (1276066131067752591392768 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))) = N3.frac (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211) (4896885923697862357792447485730151387976249915856599575336896725792353593980044969581596402953810920290417044717497450408693094916331713963241274999731912704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4896885923697862357792447485730151387976249915856599575336896725792353593980044969581596402953810920290417044717497450408693094916331713963241274999731912704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211 : Int) * (2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 : Int) = (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211 : Int) * 1 * 4896885923697862357792447485730151387976249915856599575336896725792353593980044969581596402953810920290417044717497450408693094916331713963241274999731912704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2)))) = N3.frac (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211) (2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G022082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G022082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G022082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G022082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160575385319 : Int) * 549755813888 - (580287692659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G022082F00LogUp - q11EdgeS000G022082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160575385318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580287692659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160575385318 : Int) = (1 : Int) * 1099511627776 * (580287692659 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G022082F00LogUp - q11EdgeS000G022082F00LogDown) / q11EdgeS000G022082F00LogDown) = N3.frac (1) (1160575385318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((26618302178109784269626333025137951304947502681651615479498465682054122031116678700849151120307030609161607326174516578859197491866712 : Int) * 2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 - (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211 : Int) * 492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385) * (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) = (50950070814019326378130560356786937245175595703405892568882205141055748350360379591593109868226699132007235397501463038637325530341390616485154536896784596989 : Int) * 492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 * 2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) = N3.frac (50950070814019326378130560356786937245175595703405892568882205141055748350360379591593109868226699132007235397501463038637325530341390616485154536896784596989) (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G022082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((50950070814019326378130560356786937245175595703405892568882205141055748350360379591593109868226699132007235397501463038637325530341390616485154536896784596989 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520) * (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 : Int) = (191796947824993048716392174104364031044191558360559057398261811891231367484028630037814185270276446970938117247597552315781792365795286285944865113924518192364027761583783277 : Int) * 942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) + ((q11EdgeS000G022082F00LogK : Rat) * L2.lo)) = N3.frac (191796947824993048716392174104364031044191558360559057398261811891231367484028630037814185270276446970938117247597552315781792365795286285944865113924518192364027761583783277) (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((26618302178109784269626333025137951304947502681651615479498465682054122031116678700849151120307030609161607326174516578859197491866712 : Int) * 2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 + (20035301446197676020058144178348495685862906508973704695106770430446677064109304709297695750491769122834106440236666443277439300799118211 : Int) * 492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385) * (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) = (50950070814019326393557742470359147780620366720734234246996643152965500965592592823037051207590863758166461125380125263219587489323623777808782798512105619459 : Int) * 492477371071185534942828243714053806266973714091820282468119968224987162866394324974507070733451592211410798611275648530473971934111385 * 2448442961848931178896223742865075693988124957928299787668448362896176796990022484790798201476905460145208522358748725204346547458165856981620637499865956352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) = N3.frac (50950070814019326393557742470359147780620366720734234246996643152965500965592592823037051207590863758166461125380125263219587489323623777808782798512105619459) (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160575385318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50950070814019326393557742470359147780620366720734234246996643152965500965592592823037051207590863758166461125380125263219587489323623777808782798512105619459 : Int) * 1160575385318 + (1 : Int) * 942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520) * (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) = (50950070814831553287421729040801789394635206531358607474612395775420563017226850372296951076981777256734499520931026139273349202198981026641895220424271364099 : Int) * 942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 * 1160575385318 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) + ((q11EdgeS000G022082F00LogUp - q11EdgeS000G022082F00LogDown) / q11EdgeS000G022082F00LogDown)) = N3.frac (50950070814831553287421729040801789394635206531358607474612395775420563017226850372296951076981777256734499520931026139273349202198981026641895220424271364099) (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G022082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((50950070814831553287421729040801789394635206531358607474612395775420563017226850372296951076981777256734499520931026139273349202198981026641895220424271364099 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520) * (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 : Int) = (191796947825070508710910370239403395635893518852784883407276559030282042010398061403766574549573184078659506641035451801093657172464707022998522735865290089863471944581710483 : Int) * 942650540311838503875046141003054142185428108802395418252352619715028066841158656644457307568608602155905281108118259203673420771393854937923945437448393195520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) + ((q11EdgeS000G022082F00LogUp - q11EdgeS000G022082F00LogDown) / q11EdgeS000G022082F00LogDown)) + ((q11EdgeS000G022082F00LogK : Rat) * L2.hi)) = N3.frac (191796947825070508710910370239403395635893518852784883407276559030282042010398061403766574549573184078659506641035451801093657172464707022998522735865290089863471944581710483) (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345798535184 : Int) * 89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 ≤ (191796947824993048716392174104364031044191558360559057398261811891231367484028630037814185270276446970938117247597552315781792365795286285944865113924518192364027761583783277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211537236794589289542579067946202886044910036981147778870528596743126385587417130861441466121363143263492971163942601565332043443317591153591407925289686639190698677501952 rfl
  have hInt114 : (191796947824993048716392174104364031044191558360559057398261811891231367484028630037814185270276446970938117247597552315781792365795286285944865113924518192364027761583783277 : Int) * 1099511627776 < ((2345798535184 : Int)+1) * 89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89686623727392890099175657950930267888169654172231672107561415269512449446890024336848796758729158149986140923576949732769367660859837825137068061435862313360809301322498047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) + ((q11EdgeS000G022082F00LogK : Rat) * L2.lo))) = N3.frac (2345798535184) 1099511627776 := root129_rdn_cert (2345798535184 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345798535185 : Int)-1) * 89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 < (191796947825070508710910370239403395635893518852784883407276559030282042010398061403766574549573184078659506641035451801093657172464707022998522735865290089863471944581710483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85379701897016458577906251126906405943705058594943424625516692435974443091410098126828355302408473414509648836685019188707667764320087745840912689455387389944556601693175807 rfl
  have hInt118 : (191796947825070508710910370239403395635893518852784883407276559030282042010398061403766574549573184078659506641035451801093657172464707022998522735865290089863471944581710483 : Int) * 1099511627776 ≤ (2345798535185 : Int) * 89898160964187479388718237018876470774214564209212819886431943866255575832477441467710238224850521293249633894740892334334699704303155416290659469361152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4518459067171020810811985891970064830509505614269395260915251430281132741067343340881882922442047878739985058055873145627031939983067670449746779905764610055443398306824192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) + ((q11EdgeS000G022082F00LogUp - q11EdgeS000G022082F00LogDown) / q11EdgeS000G022082F00LogDown)) + ((q11EdgeS000G022082F00LogK : Rat) * L2.hi))) = N3.frac (2345798535185) 1099511627776 := root129_rup_cert (2345798535185 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G022082F00LogPositive.lo = N3.frac (146612408449) (68719476736) := rfl
  have hBridge121 : q11EdgeS000G022082F00LogPositive.hi = N3.frac (2345798535185) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345798535184 : Int) * 68719476736 = (146612408449 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) + ((q11EdgeS000G022082F00LogK : Rat) * L2.lo))) = q11EdgeS000G022082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345798535185 : Int) * 1099511627776 = (2345798535185 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F00LogY * q11EdgeS000G022082F00LogP6) / ((1 : Rat) - (q11EdgeS000G022082F00LogY ^ 2))))) + ((q11EdgeS000G022082F00LogUp - q11EdgeS000G022082F00LogDown) / q11EdgeS000G022082F00LogDown)) + ((q11EdgeS000G022082F00LogK : Rat) * L2.hi))) = q11EdgeS000G022082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G022082F00LogValue : QI := ⟨((146612408449 : Rat) / 68719476736), ((2345798535185 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082F00LogValue_exact : logI q11EdgeS000G022082F00LogArgument = q11EdgeS000G022082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082F00LogArgument q11EdgeS000G022082F00LogK q11EdgeS000G022082F00LogPositive q11EdgeS000G022082F00LogValue q11EdgeS000G022082F00LogK_exact q11EdgeS000G022082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F00LogArgument = N3.frac (211233217921444248950697860337510572409807081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (211233217921444248950697860337510572409807081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211233217921444248950697860337510572409807080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F00LogPositive.lo = N3.frac (146612408449) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G022082F00LogPositive.hi = N3.frac (2345798535185) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082F00LogValue.lo = N3.frac (146612408449) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G022082F00LogValue.hi = N3.frac (2345798535185) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146612408449 : Int) * 68719476736 = (146612408449 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G022082F00LogPositive.lo = q11EdgeS000G022082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345798535185 : Int) * 1099511627776 = (2345798535185 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082F00LogPositive.hi = q11EdgeS000G022082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082F00AtanMagnitude : Rat := ((692024808563693003321 : Rat) / 9410262650000000000)
def q11EdgeS000G022082F00AtanReduced : Rat := ((9410262650000000000 : Rat) / 692024808563693003321)
def q11EdgeS000G022082F00AtanRatio : Rat := ((9410262650000000000 : Rat) / 692024808563693003321)
def q11EdgeS000G022082F00AtanDown : Rat := ((7475666389 : Rat) / 549755813888)
def q11EdgeS000G022082F00AtanUp : Rat := ((14951332779 : Rat) / 1099511627776)
def q11EdgeS000G022082F00AtanIndex : Nat := 0
theorem q11EdgeS000G022082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082F00AtanArgument = q11EdgeS000G022082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082F00AtanArgument = N3.frac (692024808563693003321) (9410262650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9410262650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9410262649999999999 rfl
  have hInt5 : (0 : Int) * 9410262650000000000 ≤ (692024808563693003321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692024808563693003321 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082F00AtanMagnitude = N3.frac (692024808563693003321) (9410262650000000000) := rfl
  have hInt8 : (9410262650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9410262650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692024808563693003321 : Int) * 9410262650000000000 = (692024808563693003321 : Int) * 9410262650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082F00AtanArgument = q11EdgeS000G022082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082F00AtanMagnitude = q11EdgeS000G022082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G022082F00AtanMagnitude = N3.frac (692024808563693003321) (9410262650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9410262650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9410262649999999999 rfl
  have hInt5 : (1 : Int) * 9410262650000000000 < (692024808563693003321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682614545913693003320 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9410262650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9410262650000000000 * (692024808563693003321 : Int) = (9410262650000000000 : Int) * 1 * (692024808563693003321 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082F00AtanMagnitude) = N3.frac (9410262650000000000) (692024808563693003321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082F00AtanReduced = N3.frac (9410262650000000000) (692024808563693003321) := rfl
  have hInt14 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9410262650000000000 : Int) * 692024808563693003321 = (9410262650000000000 : Int) * 692024808563693003321 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082F00AtanMagnitude) = q11EdgeS000G022082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082F00AtanIndex_exact : atIdx q11EdgeS000G022082F00AtanReduced = q11EdgeS000G022082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G022082F00AtanReduced = N3.frac (9410262650000000000) (692024808563693003321) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (692024808563693003321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692024808563693003320 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9410262650000000000 : Int) * 8 < (1 : Int) * 692024808563693003321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616742707363693003320 rfl
  have hBridge13 : q11EdgeS000G022082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082F00AtanIndex]
theorem q11EdgeS000G022082F00AtanRatio_exact : (q11EdgeS000G022082F00AtanReduced - (q11EdgeS000G022082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082F00AtanReduced * ((q11EdgeS000G022082F00AtanIndex : Rat) / 4)) = q11EdgeS000G022082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G022082F00AtanReduced = N3.frac (9410262650000000000) (692024808563693003321) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9410262650000000000 : Int) * 1 - (0 : Int) * 692024808563693003321) * (692024808563693003321 : Int) = (9410262650000000000 : Int) * 692024808563693003321 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082F00AtanReduced - ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (9410262650000000000) (692024808563693003321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9410262650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 692024808563693003321 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082F00AtanReduced * ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082F00AtanReduced * ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9410262650000000000 : Int) * 1 * (692024808563693003321 : Int) = (9410262650000000000 : Int) * 692024808563693003321 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F00AtanReduced - ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F00AtanReduced * ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9410262650000000000) (692024808563693003321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082F00AtanRatio = N3.frac (9410262650000000000) (692024808563693003321) := rfl
  have hInt35 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (692024808563693003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9410262650000000000 : Int) * 692024808563693003321 = (9410262650000000000 : Int) * 692024808563693003321 := rfl
  have hBridge38 : ((q11EdgeS000G022082F00AtanReduced - ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F00AtanReduced * ((q11EdgeS000G022082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082F00AtanDown_exact : rdn q11EdgeS000G022082F00AtanRatio = q11EdgeS000G022082F00AtanDown := by
  have hBridge1 : q11EdgeS000G022082F00AtanRatio = N3.frac (9410262650000000000) (692024808563693003321) := rfl
  have hInt2 : 0 < (692024808563693003321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14951332778 : Int) * 692024808563693003321 ≤ (9410262650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633677065117469844262 rfl
  have hInt4 : (9410262650000000000 : Int) * 1099511627776 < ((14951332778 : Int)+1) * 692024808563693003321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58347743446223159058 rfl
  have hBridge5 : (rdn q11EdgeS000G022082F00AtanRatio) = N3.frac (14951332778) 1099511627776 := root129_rdn_cert (14951332778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14951332778 : Int) * 549755813888 = (7475666389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082F00AtanRatio) = q11EdgeS000G022082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082F00AtanUp_exact : rup q11EdgeS000G022082F00AtanRatio = q11EdgeS000G022082F00AtanUp := by
  have hBridge1 : q11EdgeS000G022082F00AtanRatio = N3.frac (9410262650000000000) (692024808563693003321) := rfl
  have hInt2 : 0 < (692024808563693003321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14951332779 : Int)-1) * 692024808563693003321 < (9410262650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633677065117469844261 rfl
  have hInt4 : (9410262650000000000 : Int) * 1099511627776 ≤ (14951332779 : Int) * 692024808563693003321 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58347743446223159059 rfl
  have hBridge5 : (rup q11EdgeS000G022082F00AtanRatio) = N3.frac (14951332779) 1099511627776 := root129_rup_cert (14951332779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F00AtanUp = N3.frac (14951332779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14951332779 : Int) * 1099511627776 = (14951332779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082F00AtanRatio) = q11EdgeS000G022082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082F00AtanH0 : Rat := ((8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G022082F00AtanH1 : Rat := ((9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G022082F00AtanH2 : Rat := ((19129114358238513988900158631626249002860510385974462181075293041021799117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G022082F00AtanH3 : Rat := ((9041741018289591992275735775639877932472761805199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G022082F00AtanH4 : Rat := ((3324043033648593611748095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G022082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F00AtanP1 : Rat := ((55885587959624299321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G022082F00AtanP2 : Rat := ((3123198941592904454914368701320201061041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G022082F00AtanP3 : Rat := ((174541809165795776463984270780207611313749786931310375853161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G022082F00AtanP4 : Rat := ((9754371628767038612757012839950899179558611015649460610816290474973782208003681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G022082F00AtanP5 : Rat := ((545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G022082F00AtanP6 : Rat := ((30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G022082F00AtanH6_exact : hsum (-q11EdgeS000G022082F00AtanDown ^ 2) 6 0 = q11EdgeS000G022082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge8 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (-55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082F00AtanH5_exact : hsum (-q11EdgeS000G022082F00AtanDown ^ 2) 5 1 = q11EdgeS000G022082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge8 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (-55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-55885587959624299321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH6)) = q11EdgeS000G022082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F00AtanDown ^ 2) 5 0 q11EdgeS000G022082F00AtanH6 q11EdgeS000G022082F00AtanH5 q11EdgeS000G022082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_86a2cf27dc1aefd0 : q11EdgeS000G022082F00AtanH4 = N3.frac (3324043033648593611748095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanH4_exact : hsum (-q11EdgeS000G022082F00AtanDown ^ 2) 4 2 = q11EdgeS000G022082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge8 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (-55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F00AtanH4 = N3.frac (3324043033648593611748095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86a2cf27dc1aefd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-55885587959624299321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-55885587959624299321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH5) = N3.frac (-55885587959624299321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-55885587959624299321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324043033648593611748095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH5)) = N3.frac (3324043033648593611748095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324043033648593611748095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324043033648593611748095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH5)) = q11EdgeS000G022082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F00AtanDown ^ 2) 4 1 q11EdgeS000G022082F00AtanH5 q11EdgeS000G022082F00AtanH4 q11EdgeS000G022082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_032b4c82321cebae : q11EdgeS000G022082F00AtanH3 = N3.frac (9041741018289591992275735775639877932472761805199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanH3_exact : hsum (-q11EdgeS000G022082F00AtanDown ^ 2) 3 3 = q11EdgeS000G022082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge8 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (-55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F00AtanH3 = N3.frac (9041741018289591992275735775639877932472761805199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_032b4c82321cebae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F00AtanH4 = N3.frac (3324043033648593611748095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86a2cf27dc1aefd0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-55885587959624299321 : Int) * (3324043033648593611748095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-185766099338544872794875256017607378331543495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH4) = N3.frac (-185766099338544872794875256017607378331543495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-185766099338544872794875256017607378331543495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041741018289591992275735775639877932472761805199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH4)) = N3.frac (9041741018289591992275735775639877932472761805199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041741018289591992275735775639877932472761805199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041741018289591992275735775639877932472761805199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH4)) = q11EdgeS000G022082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F00AtanDown ^ 2) 3 2 q11EdgeS000G022082F00AtanH4 q11EdgeS000G022082F00AtanH3 q11EdgeS000G022082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eec30224be7cfea8 : q11EdgeS000G022082F00AtanH2 = N3.frac (19129114358238513988900158631626249002860510385974462181075293041021799117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanH2_exact : hsum (-q11EdgeS000G022082F00AtanDown ^ 2) 2 4 = q11EdgeS000G022082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge8 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (-55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F00AtanH2 = N3.frac (19129114358238513988900158631626249002860510385974462181075293041021799117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eec30224be7cfea8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F00AtanH3 = N3.frac (9041741018289591992275735775639877932472761805199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_032b4c82321cebae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-55885587959624299321 : Int) * (9041741018289591992275735775639877932472761805199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-505303012985765973796923721133110266792736976369869967044821469969879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH3) = N3.frac (-505303012985765973796923721133110266792736976369869967044821469969879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-505303012985765973796923721133110266792736976369869967044821469969879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129114358238513988900158631626249002860510385974462181075293041021799117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH3)) = N3.frac (19129114358238513988900158631626249002860510385974462181075293041021799117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129114358238513988900158631626249002860510385974462181075293041021799117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129114358238513988900158631626249002860510385974462181075293041021799117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH3)) = q11EdgeS000G022082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F00AtanDown ^ 2) 2 3 q11EdgeS000G022082F00AtanH3 q11EdgeS000G022082F00AtanH2 q11EdgeS000G022082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2da51dd97eb1cd6f : q11EdgeS000G022082F00AtanH1 = N3.frac (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanH1_exact : hsum (-q11EdgeS000G022082F00AtanDown ^ 2) 1 5 = q11EdgeS000G022082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge8 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (-55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F00AtanH1 = N3.frac (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2da51dd97eb1cd6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F00AtanH2 = N3.frac (19129114358238513988900158631626249002860510385974462181075293041021799117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eec30224be7cfea8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-55885587959624299321 : Int) * (19129114358238513988900158631626249002860510385974462181075293041021799117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1069041803057050602933311419916121188433113652161271589839879579108709834284917966537941499557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH2) = N3.frac (-1069041803057050602933311419916121188433113652161271589839879579108709834284917966537941499557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1069041803057050602933311419916121188433113652161271589839879579108709834284917966537941499557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH2)) = N3.frac (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH2)) = q11EdgeS000G022082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F00AtanDown ^ 2) 1 4 q11EdgeS000G022082F00AtanH2 q11EdgeS000G022082F00AtanH1 q11EdgeS000G022082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2589ae7a70b0ab32 : q11EdgeS000G022082F00AtanH0 = N3.frac (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanH0_exact : hsum (-q11EdgeS000G022082F00AtanDown ^ 2) 0 6 = q11EdgeS000G022082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge8 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (-55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F00AtanH0 = N3.frac (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2589ae7a70b0ab32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F00AtanH1 = N3.frac (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2da51dd97eb1cd6f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-55885587959624299321 : Int) * (9635903717918236485202731026962242833366737680574143217819664249462546693590089438582373036671323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-538508144798190417612277957325546313963512359646113896898491695114228443212161007326311224496681400778762372049071683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH1) = N3.frac (-538508144798190417612277957325546313963512359646113896898491695114228443212161007326311224496681400778762372049071683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-538508144798190417612277957325546313963512359646113896898491695114228443212161007326311224496681400778762372049071683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH1)) = N3.frac (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F00AtanDown ^ 2)) * q11EdgeS000G022082F00AtanH1)) = q11EdgeS000G022082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F00AtanDown ^ 2) 0 5 q11EdgeS000G022082F00AtanH1 q11EdgeS000G022082F00AtanH0 q11EdgeS000G022082F00AtanH1_exact hBridge33
theorem q11EdgeS000G022082F00AtanP0_exact : (q11EdgeS000G022082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63933d5f2d683e49 : q11EdgeS000G022082F00AtanP1 = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanP1_exact : (q11EdgeS000G022082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G022082F00AtanP1 = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63933d5f2d683e49
  have hBridge2 : q11EdgeS000G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge10 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (55885587959624299321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00AtanP0 * (q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55885587959624299321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (55885587959624299321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F00AtanP0 * (q11EdgeS000G022082F00AtanDown ^ 2)) = q11EdgeS000G022082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00AtanDown ^ 2) 0 q11EdgeS000G022082F00AtanP0 q11EdgeS000G022082F00AtanP1 q11EdgeS000G022082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab225d7d9fcd775d : q11EdgeS000G022082F00AtanP2 = N3.frac (3123198941592904454914368701320201061041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanP2_exact : (q11EdgeS000G022082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G022082F00AtanP2 = N3.frac (3123198941592904454914368701320201061041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab225d7d9fcd775d
  have hBridge2 : q11EdgeS000G022082F00AtanP1 = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63933d5f2d683e49
  have hBridge3 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge10 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55885587959624299321 : Int) * (55885587959624299321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3123198941592904454914368701320201061041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00AtanP1 * (q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (3123198941592904454914368701320201061041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3123198941592904454914368701320201061041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3123198941592904454914368701320201061041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F00AtanP1 * (q11EdgeS000G022082F00AtanDown ^ 2)) = q11EdgeS000G022082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00AtanDown ^ 2) 1 q11EdgeS000G022082F00AtanP1 q11EdgeS000G022082F00AtanP2 q11EdgeS000G022082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31e01e567bce6114 : q11EdgeS000G022082F00AtanP3 = N3.frac (174541809165795776463984270780207611313749786931310375853161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanP3_exact : (q11EdgeS000G022082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G022082F00AtanP3 = N3.frac (174541809165795776463984270780207611313749786931310375853161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_31e01e567bce6114
  have hBridge2 : q11EdgeS000G022082F00AtanP2 = N3.frac (3123198941592904454914368701320201061041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab225d7d9fcd775d
  have hBridge3 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge10 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3123198941592904454914368701320201061041 : Int) * (55885587959624299321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (174541809165795776463984270780207611313749786931310375853161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00AtanP2 * (q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (174541809165795776463984270780207611313749786931310375853161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174541809165795776463984270780207611313749786931310375853161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (174541809165795776463984270780207611313749786931310375853161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F00AtanP2 * (q11EdgeS000G022082F00AtanDown ^ 2)) = q11EdgeS000G022082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00AtanDown ^ 2) 2 q11EdgeS000G022082F00AtanP2 q11EdgeS000G022082F00AtanP3 q11EdgeS000G022082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8395a0bb63004eec : q11EdgeS000G022082F00AtanP4 = N3.frac (9754371628767038612757012839950899179558611015649460610816290474973782208003681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanP4_exact : (q11EdgeS000G022082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G022082F00AtanP4 = N3.frac (9754371628767038612757012839950899179558611015649460610816290474973782208003681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8395a0bb63004eec
  have hBridge2 : q11EdgeS000G022082F00AtanP3 = N3.frac (174541809165795776463984270780207611313749786931310375853161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_31e01e567bce6114
  have hBridge3 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge10 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174541809165795776463984270780207611313749786931310375853161 : Int) * (55885587959624299321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9754371628767038612757012839950899179558611015649460610816290474973782208003681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00AtanP3 * (q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (9754371628767038612757012839950899179558611015649460610816290474973782208003681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9754371628767038612757012839950899179558611015649460610816290474973782208003681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9754371628767038612757012839950899179558611015649460610816290474973782208003681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F00AtanP3 * (q11EdgeS000G022082F00AtanDown ^ 2)) = q11EdgeS000G022082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00AtanDown ^ 2) 3 q11EdgeS000G022082F00AtanP3 q11EdgeS000G022082F00AtanP4 q11EdgeS000G022082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7cab518e6734977d : q11EdgeS000G022082F00AtanP5 = N3.frac (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanP5_exact : (q11EdgeS000G022082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G022082F00AtanP5 = N3.frac (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cab518e6734977d
  have hBridge2 : q11EdgeS000G022082F00AtanP4 = N3.frac (9754371628767038612757012839950899179558611015649460610816290474973782208003681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8395a0bb63004eec
  have hBridge3 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge10 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9754371628767038612757012839950899179558611015649460610816290474973782208003681 : Int) * (55885587959624299321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00AtanP4 * (q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F00AtanP4 * (q11EdgeS000G022082F00AtanDown ^ 2)) = q11EdgeS000G022082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00AtanDown ^ 2) 4 q11EdgeS000G022082F00AtanP4 q11EdgeS000G022082F00AtanP5 q11EdgeS000G022082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_119336e4e790be3f : q11EdgeS000G022082F00AtanP6 = N3.frac (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanP6_exact : (q11EdgeS000G022082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G022082F00AtanP6 = N3.frac (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_119336e4e790be3f
  have hBridge2 : q11EdgeS000G022082F00AtanP5 = N3.frac (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cab518e6734977d
  have hBridge3 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7475666389 : Int) * (7475666389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55885587959624299321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F00AtanDown ^ 2) = (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanDown) := pow_two q11EdgeS000G022082F00AtanDown
  have hBridge10 : (q11EdgeS000G022082F00AtanDown ^ 2) = N3.frac (55885587959624299321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (545128793650324078697802306834293350394333318742082154413452746762590049203563848046535657813800601 : Int) * (55885587959624299321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F00AtanP5 * (q11EdgeS000G022082F00AtanDown ^ 2)) = N3.frac (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F00AtanP5 * (q11EdgeS000G022082F00AtanDown ^ 2)) = q11EdgeS000G022082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F00AtanDown ^ 2) 5 q11EdgeS000G022082F00AtanP5 q11EdgeS000G022082F00AtanP6 q11EdgeS000G022082F00AtanP5_exact hBridge19
def q11EdgeS000G022082F00AtanSeries : QI := ⟨((256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Rat) / (45045 * 2 ^ 507)), ((256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082F00AtanShifted : QI := ⟨((256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Rat) / (45045 * 2 ^ 507)), ((256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082F00AtanPositive : QI := ⟨((560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G022082F00AtanValue : QI := ⟨((1712158414847 : Rat) / 1099511627776), ((1712158414849 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7aabe6f7d3cf34d0 : q11EdgeS000G022082F00AtanSeries.lo = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15198d3b1d1ef82a : q11EdgeS000G022082F00AtanSeries.hi = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanSeries_exact : atser q11EdgeS000G022082F00AtanRatio = q11EdgeS000G022082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082F00AtanRatio q11EdgeS000G022082F00AtanDown q11EdgeS000G022082F00AtanUp q11EdgeS000G022082F00AtanH0 q11EdgeS000G022082F00AtanP6 q11EdgeS000G022082F00AtanSeries
    q11EdgeS000G022082F00AtanDown_exact q11EdgeS000G022082F00AtanUp_exact q11EdgeS000G022082F00AtanH0_exact q11EdgeS000G022082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F00AtanDown = N3.frac (7475666389) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082F00AtanUp = N3.frac (14951332779) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082F00AtanH0 = N3.frac (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2589ae7a70b0ab32
  have hBridge7 : q11EdgeS000G022082F00AtanP6 = N3.frac (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_119336e4e790be3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7475666389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7475666389 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7475666389 : Int) * (8737250385967641519697387654650522251100519468258771339187315053630417031604009264179901373458782211104499060758390444477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (65316769042655574950402642340974448733848771649302249254799129721578641031215242813874310346900754852425006195193568295515479583553 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanH0) = N3.frac (65316769042655574950402642340974448733848771649302249254799129721578641031215242813874310346900754852425006195193568295515479583553) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7475666389 : Int) * (30464843146869070524655115432341996415420205017891012848415591995217414388493375242196320331098678518848007418633691921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (227745003959206101104834842254474266155915307963736988416067592982184273491544913647251766438671742445668352059102542996800543269 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanP6) = N3.frac (227745003959206101104834842254474266155915307963736988416067592982184273491544913647251766438671742445668352059102542996800543269) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (227745003959206101104834842254474266155915307963736988416067592982184273491544913647251766438671742445668352059102542996800543269 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (227745003959206101104834842254474266155915307963736988416067592982184273491544913647251766438671742445668352059102542996800543269 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanP6) / (13 : Rat)) = N3.frac (227745003959206101104834842254474266155915307963736988416067592982184273491544913647251766438671742445668352059102542996800543269) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((65316769042655574950402642340974448733848771649302249254799129721578641031215242813874310346900754852425006195193568295515479583553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (227745003959206101104834842254474266155915307963736988416067592982184273491544913647251766438671742445668352059102542996800543269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanH0) - ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanP6) / (13 : Rat))) = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((65316769042655574950402642340974448733848771649302249254799129721578641031215242813874310346900754852425006195193568295515479583553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (227745003959206101104834842254474266155915307963736988416067592982184273491544913647251766438671742445668352059102542996800543269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (256630167785783443382227064999489293461760442388682757918356667616889023109725481738164511942087437868519443711815447815379208270762211836006930892138077901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanH0) + ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanP6) / (13 : Rat))) = N3.frac (256630167785783443382227064999489293461760442388682757918356667616889023109725481738164511942087437868519443711815447815379208270762211836006930892138077901) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14951332779 : Int) * 549755813888 - (7475666389 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G022082F00AtanUp - q11EdgeS000G022082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((256630167785783443382227064999489293461760442388682757918356667616889023109725481738164511942087437868519443711815447815379208270762211836006930892138077901 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanH0) + ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F00AtanUp - q11EdgeS000G022082F00AtanDown)) = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082F00AtanSeries.lo = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7aabe6f7d3cf34d0
  have hBridge52 : q11EdgeS000G022082F00AtanSeries.hi = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15198d3b1d1ef82a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanH0) - ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanP6) / (13 : Rat))) = q11EdgeS000G022082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanH0) + ((q11EdgeS000G022082F00AtanDown * q11EdgeS000G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F00AtanUp - q11EdgeS000G022082F00AtanDown)) = q11EdgeS000G022082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c07d292dc5859a56 : q11EdgeS000G022082F00AtanShifted.lo = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3a054483d63ebdb : q11EdgeS000G022082F00AtanShifted.hi = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanShifted_exact : atanS q11EdgeS000G022082F00AtanReduced = q11EdgeS000G022082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082F00AtanReduced q11EdgeS000G022082F00AtanRatio q11EdgeS000G022082F00AtanIndex q11EdgeS000G022082F00AtanSeries q11EdgeS000G022082F00AtanShifted
    q11EdgeS000G022082F00AtanIndex_exact q11EdgeS000G022082F00AtanRatio_exact q11EdgeS000G022082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F00AtanSeries.lo = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7aabe6f7d3cf34d0
  have hBridge5 : q11EdgeS000G022082F00AtanSeries.hi = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15198d3b1d1ef82a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082F00AtanSeries.lo) = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082F00AtanSeries.hi) = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082F00AtanShifted.lo = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c07d292dc5859a56
  have hBridge17 : q11EdgeS000G022082F00AtanShifted.hi = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3a054483d63ebdb
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082F00AtanSeries.lo) = q11EdgeS000G022082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082F00AtanSeries.hi) = q11EdgeS000G022082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c5cec03be0a130fc : q11EdgeS000G022082F00AtanPositive.lo = N3.frac (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5ec90ae1d64e1be : q11EdgeS000G022082F00AtanPositive.hi = N3.frac (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F00AtanPositive_exact : atanP q11EdgeS000G022082F00AtanMagnitude = q11EdgeS000G022082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082F00AtanMagnitude q11EdgeS000G022082F00AtanReduced q11EdgeS000G022082F00AtanShifted q11EdgeS000G022082F00AtanPositive
    q11EdgeS000G022082F00AtanReduced_exact q11EdgeS000G022082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F00AtanMagnitude = N3.frac (692024808563693003321) (9410262650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9410262650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9410262649999999999 rfl
  have hInt7 : (1 : Int) * 9410262650000000000 < (692024808563693003321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682614545913693003320 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082F00AtanShifted.lo = N3.frac (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c07d292dc5859a56
  have hBridge24 : q11EdgeS000G022082F00AtanShifted.hi = N3.frac (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3a054483d63ebdb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (256630167802948868607933103825488322662936367222965668481875176587891308906395998092551272483874448172779086758799628004876737729786315115361611166994259661 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F00AtanShifted.hi) = N3.frac (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (256630167785783443382225486726611856163479785883225934411692207123804834412395758389745145405072141462267868257074027820204059789082442255383963064373223731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F00AtanShifted.lo) = N3.frac (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082F00AtanPositive.lo = N3.frac (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5cec03be0a130fc
  have hBridge46 : q11EdgeS000G022082F00AtanPositive.hi = N3.frac (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5ec90ae1d64e1be
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F00AtanShifted.hi) = q11EdgeS000G022082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F00AtanShifted.lo) = q11EdgeS000G022082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082F00AtanValue_exact : atanI q11EdgeS000G022082F00AtanArgument = q11EdgeS000G022082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082F00AtanArgument q11EdgeS000G022082F00AtanMagnitude q11EdgeS000G022082F00AtanPositive q11EdgeS000G022082F00AtanValue
    q11EdgeS000G022082F00AtanMagnitude_exact q11EdgeS000G022082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F00AtanArgument = N3.frac (692024808563693003321) (9410262650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9410262650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9410262649999999999 rfl
  have hInt7 : (0 : Int) * 9410262650000000000 ≤ (692024808563693003321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692024808563693003321 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F00AtanPositive.lo = N3.frac (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5cec03be0a130fc
  have hBridge10 : q11EdgeS000G022082F00AtanPositive.hi = N3.frac (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5ec90ae1d64e1be
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712158414847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 145302624183927210686243291774337883508907680795479781922671255244177790878086559653654702151447942425051751615248155817215871260510836283005272014941265742201263275114496 rfl
  have hInt13 : (560568375484971756014966330334515031856665375415990835678376888304768727272987787575654303370895030245402665148133322388462384377644934978594421710312516571858610100882471 : Int) * 1099511627776 < ((1712158414847 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214682434245471496673971869098707047671753063745559899332882601386413876258262476783642420184539246927637922912403073183297291144541428194746640888533934257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G022082F00AtanPositive.lo) = N3.frac (1712158414847) 1099511627776 := root129_rdn_cert (1712158414847 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712158414849 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145302626162999097311191139136678854591802251922134612250309410057513112395612146627345198995389455792679946617758484722160026217742842218794778349619007210190240871350271 rfl
  have hInt17 : (560568375485299160520125241853676118153542145902281638147813650154764393408719601958119207184611792569131799428135356117068497048163437722031009435916212570036249059931097 : Int) * 1099511627776 ≤ (1712158414849 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214682432266399610049024021736366076588858492618905069005244446573078554740736889809951923340597733560009727909892744278353136187309422258957134553856192789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G022082F00AtanPositive.hi) = N3.frac (1712158414849) 1099511627776 := root129_rup_cert (1712158414849 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082F00AtanValue.lo = N3.frac (1712158414847) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082F00AtanValue.hi = N3.frac (1712158414849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712158414847 : Int) * 1099511627776 = (1712158414847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082F00AtanPositive.lo) = q11EdgeS000G022082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712158414849 : Int) * 1099511627776 = (1712158414849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082F00AtanPositive.hi) = q11EdgeS000G022082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082F00 : EV := ⟨⟨((70221906957 : Rat) / 274877906944), ((140443813915 : Rat) / 549755813888)⟩, ⟨((146612408449 : Rat) / 137438953472), ((2345798535185 : Rat) / 2199023255552)⟩, ⟨((1712158414847 : Rat) / 1099511627776), ((1712158414849 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082F00AtU_exact : edge q11EdgeS000G022082F00U q11EdgeS000G022082Y = q11EdgeS000G022082F00 := by
  refine q11Edge082_exact q11EdgeS000G022082F00U q11EdgeS000G022082Y q11EdgeS000G022082F00LogArgument q11EdgeS000G022082F00AtanArgument q11EdgeS000G022082F00LogValue q11EdgeS000G022082F00AtanValue q11EdgeS000G022082F00
    q11EdgeS000G022082F00LogArgument_exact q11EdgeS000G022082F00AtanArgument_exact q11EdgeS000G022082F00LogValue_exact q11EdgeS000G022082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F00U = N3.frac (14532520979837553069741) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (14532520979837553069741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532520979837553069741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082F00LogValue.lo = N3.frac (146612408449) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G022082F00LogValue.hi = N3.frac (2345798535185) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (146612408449 : Int) * (137438953472 : Int) = (146612408449 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.lo) = N3.frac (146612408449) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345798535185 : Int) * (2199023255552 : Int) = (2345798535185 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.hi) = N3.frac (2345798535185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082F00AtanValue.lo = N3.frac (1712158414847) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082F00AtanValue.hi = N3.frac (1712158414849) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((146612408449 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9173454977 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.lo) - (1 : Rat)) = N3.frac (9173454977) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532520979837553069741 : Int) * (9173454977 : Int) * (687399464111438840681715466240000 : Int) = (133313426910847717859117204550957 : Int) * 5001489364887230045000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.lo) - (1 : Rat))) = N3.frac (133313426910847717859117204550957) (687399464111438840681715466240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1712158414847 : Int) * (8592493301392985508521443328 : Int) = (528670418788244563836796875 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.lo) = N3.frac (528670418788244563836796875) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((133313426910847717859117204550957 : Int) * 8592493301392985508521443328 + (528670418788244563836796875 : Int) * 687399464111438840681715466240000) * (687399464111438840681715466240000 : Int) = (175607060413907282966060954550957 : Int) * 687399464111438840681715466240000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.lo)) = N3.frac (175607060413907282966060954550957) (687399464111438840681715466240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345798535185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146775279633 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.hi) - (1 : Rat)) = N3.frac (146775279633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532520979837553069741 : Int) * (146775279633 : Int) * (10998391425783021450907447459840000 : Int) = (2133014830588096006725712825885053 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.hi) - (1 : Rat))) = N3.frac (2133014830588096006725712825885053) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1712158414849 : Int) * (8592493301392985508521443328 : Int) = (528670418788862112323203125 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.hi) = N3.frac (528670418788862112323203125) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2133014830588096006725712825885053 : Int) * 8592493301392985508521443328 + (528670418788862112323203125 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (2809712966637839510499412825885053 : Int) * 10998391425783021450907447459840000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.hi)) = N3.frac (2809712966637839510499412825885053) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687399464111438840681715466240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (280887627828 : Int) * 687399464111438840681715466240000 ≤ (175607060413907282966060954550957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153093203365637815346467681861632 rfl
  have hInt80 : (175607060413907282966060954550957 : Int) * 1099511627776 < ((280887627828 : Int)+1) * 687399464111438840681715466240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534306260745801025335247784378367 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.lo))) = N3.frac (280887627828) 1099511627776 := root129_rdn_cert (280887627828 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((280887627830 : Int)-1) * 10998391425783021450907447459840000 < (2809712966637839510499412825885053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8298897855441742457177348010672127 rfl
  have hInt84 : (2809712966637839510499412825885053 : Int) * 1099511627776 ≤ (280887627830 : Int) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2699493570341278993730099449167872 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.hi))) = N3.frac (280887627830) 1099511627776 := root129_rup_cert (280887627830 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082F00.g.lo = N3.frac (70221906957) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (280887627828 : Int) * 274877906944 = (70221906957 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.lo))) = q11EdgeS000G022082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082F00.g.hi = N3.frac (140443813915) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (280887627830 : Int) * 549755813888 = (140443813915 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F00AtanValue.hi))) = q11EdgeS000G022082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082F00.l.lo = N3.frac (146612408449) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (146612408449 : Int) * 137438953472 = (146612408449 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.lo) = q11EdgeS000G022082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082F00.l.hi = N3.frac (2345798535185) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345798535185 : Int) * 2199023255552 = (2345798535185 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F00LogValue.hi) = q11EdgeS000G022082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082F00.a.lo = N3.frac (1712158414847) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712158414847 : Int) * 1099511627776 = (1712158414847 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082F00AtanValue.lo = q11EdgeS000G022082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082F00.a.hi = N3.frac (1712158414849) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712158414849 : Int) * 1099511627776 = (1712158414849 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082F00AtanValue.hi = q11EdgeS000G022082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082F00_exact : edge (q11EdgeS000G022082X + frequencyEdge 0) q11EdgeS000G022082Y = q11EdgeS000G022082F00 := by
  rw [q11EdgeS000G022082F00U_exact]
  exact q11EdgeS000G022082F00AtU_exact

end Li2Lean.P0.Q11Data
end
