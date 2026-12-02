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
def q11EdgeS000G022082E2U : Rat := ((2028797567619477957241 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082E2LogArgument : Rat := ((4155071462404325629227594604801482224332081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082E2AtanArgument : Rat := ((2028797567619477957241 : Rat) / 197615515650000000000)
theorem q11EdgeS000G022082E2U_exact : q11EdgeS000G022082X - 2 = q11EdgeS000G022082E2U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 1 - (2 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (2028797567619477957241 : Int) * 5001489364887230045000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082X - (2 : Rat)) = N3.frac (2028797567619477957241) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082E2U = N3.frac (2028797567619477957241) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2028797567619477957241 : Int) * 5001489364887230045000 = (2028797567619477957241 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X - (2 : Rat)) = q11EdgeS000G022082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082E2LogArgument_exact : q11EdgeS000G022082E2U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082E2LogArgument := by
  have hBridge1 : q11EdgeS000G022082E2U = N3.frac (2028797567619477957241) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028797567619477957241 : Int) * (2028797567619477957241 : Int) * (25014895867080067763764659912750702025000000 : Int) = (4116019570378710234305094604801482224332081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082E2U * q11EdgeS000G022082E2U) = N3.frac (4116019570378710234305094604801482224332081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2U ^ 2) = (q11EdgeS000G022082E2U * q11EdgeS000G022082E2U) := pow_two q11EdgeS000G022082E2U
  have hBridge8 : (q11EdgeS000G022082E2U ^ 2) = N3.frac (4116019570378710234305094604801482224332081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4116019570378710234305094604801482224332081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (4155071462404325629227594604801482224332081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082E2U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (4155071462404325629227594604801482224332081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082E2LogArgument = N3.frac (4155071462404325629227594604801482224332081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4155071462404325629227594604801482224332081 : Int) * 25014895867080067763764659912750702025000000 = (4155071462404325629227594604801482224332081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082E2U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082E2AtanArgument_exact : q11EdgeS000G022082E2U / q11EdgeS000G022082Y = q11EdgeS000G022082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G022082E2U = N3.frac (2028797567619477957241) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2028797567619477957241 : Int) * 1000297872977446009 * (197615515650000000000 : Int) = (2028797567619477957241 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082E2U / q11EdgeS000G022082Y) = N3.frac (2028797567619477957241) (197615515650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082E2AtanArgument = N3.frac (2028797567619477957241) (197615515650000000000) := rfl
  have hInt10 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2028797567619477957241 : Int) * 197615515650000000000 = (2028797567619477957241 : Int) * 197615515650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082E2U / q11EdgeS000G022082Y) = q11EdgeS000G022082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082E2LogK : Int := -3
def q11EdgeS000G022082E2LogDown : Rat := ((730532625269 : Rat) / 549755813888)
def q11EdgeS000G022082E2LogUp : Rat := ((1461065250539 : Rat) / 1099511627776)
def q11EdgeS000G022082E2LogY : Rat := ((180776811381 : Rat) / 1280288439157)
theorem q11EdgeS000G022082E2LogK_exact : logRed q11EdgeS000G022082E2LogArgument = q11EdgeS000G022082E2LogK := by
  have hBridge1 : q11EdgeS000G022082E2LogArgument = N3.frac (4155071462404325629227594604801482224332081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2569558127719387829785140369562829892957679 : Int) * 4155071462404325629227594604801482224332081 + (426813595555542262547244105609363138650855 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082E2LogArgument.num = (4155071462404325629227594604801482224332081 : Int) ∧ q11EdgeS000G022082E2LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (-2569558127719387829785140369562829892957679) (426813595555542262547244105609363138650855) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4155071462404325629227594604801482224332081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4155071462404325629227594604801482224332081 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4155071462404325629227594604801482224332081 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3126861983385008470470582489093837753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4155071462404325629227594604801482224332081 : Int) * 8 * (3126861983385008470470582489093837753125000 : Int) = (4155071462404325629227594604801482224332081 : Int) * 25014895867080067763764659912750702025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G022082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4155071462404325629227594604801482224332081) (3126861983385008470470582489093837753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3126861983385008470470582489093837753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126861983385008470470582489093837753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4155071462404325629227594604801482224332081 : Int) * 3 ≤ (4 : Int) * 3126861983385008470470582489093837753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42233546327056994199546141970904339503757 rfl
  have hBridge43 : (q11EdgeS000G022082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3126861983385008470470582489093837753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126861983385008470470582489093837753124999 rfl
  have hInt46 : (2 : Int) * 3126861983385008470470582489093837753125000 ≤ (4155071462404325629227594604801482224332081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6211490420442959946741618836216771166746243 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G022082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4155071462404325629227594604801482224332081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G022082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G022082E2LogDown_exact : rdn (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK) = q11EdgeS000G022082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G022082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G022082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G022082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G022082E2LogArgument = N3.frac (4155071462404325629227594604801482224332081) (25014895867080067763764659912750702025000000) := rfl
  have hInt11 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3126861983385008470470582489093837753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4155071462404325629227594604801482224332081 : Int) * 8 * (3126861983385008470470582489093837753125000 : Int) = (4155071462404325629227594604801482224332081 : Int) * 25014895867080067763764659912750702025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK) = N3.frac (4155071462404325629227594604801482224332081) (3126861983385008470470582489093837753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3126861983385008470470582489093837753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1461065250538 : Int) * 3126861983385008470470582489093837753125000 ≤ (4155071462404325629227594604801482224332081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1619865034234206315629436451394457256231856 rfl
  have hInt19 : (4155071462404325629227594604801482224332081 : Int) * 1099511627776 < ((1461065250538 : Int)+1) * 3126861983385008470470582489093837753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1506996949150802154841146037699380496893143 rfl
  have hBridge20 : (rdn (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK)) = N3.frac (1461065250538) 1099511627776 := root129_rdn_cert (1461065250538 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G022082E2LogDown = N3.frac (730532625269) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1461065250538 : Int) * 549755813888 = (730532625269 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK)) = q11EdgeS000G022082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G022082E2LogUp_exact : rup (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK) = q11EdgeS000G022082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G022082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G022082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G022082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G022082E2LogArgument = N3.frac (4155071462404325629227594604801482224332081) (25014895867080067763764659912750702025000000) := rfl
  have hInt18 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3126861983385008470470582489093837753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4155071462404325629227594604801482224332081 : Int) * 8 * (3126861983385008470470582489093837753125000 : Int) = (4155071462404325629227594604801482224332081 : Int) * 25014895867080067763764659912750702025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK) = N3.frac (4155071462404325629227594604801482224332081) (3126861983385008470470582489093837753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3126861983385008470470582489093837753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1461065250539 : Int)-1) * 3126861983385008470470582489093837753125000 < (4155071462404325629227594604801482224332081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619865034234206315629436451394457256231855 rfl
  have hInt26 : (4155071462404325629227594604801482224332081 : Int) * 1099511627776 ≤ (1461065250539 : Int) * 3126861983385008470470582489093837753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1506996949150802154841146037699380496893144 rfl
  have hBridge27 : (rup (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK)) = N3.frac (1461065250539) 1099511627776 := root129_rup_cert (1461065250539 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G022082E2LogUp = N3.frac (1461065250539) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1461065250539 : Int) * 1099511627776 = (1461065250539 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G022082E2LogArgument / pow2z q11EdgeS000G022082E2LogK)) = q11EdgeS000G022082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G022082E2LogY_exact : logCoordinate q11EdgeS000G022082E2LogDown = q11EdgeS000G022082E2LogY := by
  have hBridge1 : q11EdgeS000G022082E2LogDown = N3.frac (730532625269) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((730532625269 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (180776811381 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082E2LogDown - (1 : Rat)) = N3.frac (180776811381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((730532625269 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1280288439157 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082E2LogDown + (1 : Rat)) = N3.frac (1280288439157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180776811381 : Int) * 549755813888 * (1280288439157 : Int) = (180776811381 : Int) * 549755813888 * (1280288439157 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082E2LogDown - (1 : Rat)) / (q11EdgeS000G022082E2LogDown + (1 : Rat))) = N3.frac (180776811381) (1280288439157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082E2LogDown = ((q11EdgeS000G022082E2LogDown - (1 : Rat)) / (q11EdgeS000G022082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082E2LogDown = N3.frac (180776811381) (1280288439157) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt23 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180776811381 : Int) * 1280288439157 = (180776811381 : Int) * 1280288439157 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082E2LogDown = q11EdgeS000G022082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082E2LogH0 : Rat := ((655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924 : Rat) / 650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695)
def q11EdgeS000G022082E2LogH1 : Rat := ((401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967 : Rat) / 1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165)
def q11EdgeS000G022082E2LogH2 : Rat := ((49144724121442024759804545330008593078306845757827304615874363227495324064 : Rat) / 242219795314864399608286072833533049085024182141006149109242635637788319695)
def q11EdgeS000G022082E2LogH3 : Rat := ((4288614314901991052209793787224747714087330673025 : Rat) / 29554524791044366947796480265534788041704946493211)
def q11EdgeS000G022082E2LogH4 : Rat := ((18324645661627475059721588 : Rat) / 162274710256467661796194251)
def q11EdgeS000G022082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082E2LogP1 : Rat := ((32680255533081651127161 : Rat) / 1639138487439067290870649)
def q11EdgeS000G022082E2LogP2 : Rat := ((1067999101707513873489364580570192661791919921 : Rat) / 2686774981004033358890589115048617094700449681201)
def q11EdgeS000G022082E2LogP3 : Rat := ((34902483552903213342236422838346714804550614923867414012591900074281 : Rat) / 4403996278452079992877928596973328165182257857109202711077138829777969449)
def q11EdgeS000G022082E2LogP4 : Rat := ((1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241 : Rat) / 7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401)
def q11EdgeS000G022082E2LogP5 : Rat := ((37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801 : Rat) / 11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249)
def q11EdgeS000G022082E2LogP6 : Rat := ((1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961 : Rat) / 19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601)
theorem q11EdgeS000G022082E2LogH6_exact : hsum (q11EdgeS000G022082E2LogY ^ 2) 6 0 = q11EdgeS000G022082E2LogH6 := by
  have hBridge1 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt2 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge6 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge8 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082E2LogH5_exact : hsum (q11EdgeS000G022082E2LogY ^ 2) 5 1 = q11EdgeS000G022082E2LogH5 := by
  have hBridge1 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt2 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge6 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge8 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32680255533081651127161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1639138487439067290870649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH6)) = q11EdgeS000G022082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 5 0 q11EdgeS000G022082E2LogH6 q11EdgeS000G022082E2LogH5 q11EdgeS000G022082E2LogH6_exact hBridge32
theorem q11EdgeS000G022082E2LogH4_exact : hsum (q11EdgeS000G022082E2LogY ^ 2) 4 2 = q11EdgeS000G022082E2LogH4 := by
  have hBridge1 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt2 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge6 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge8 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E2LogH4 = N3.frac (18324645661627475059721588) (162274710256467661796194251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18030523361829740199577139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32680255533081651127161 : Int) * (1 : Int) * (18030523361829740199577139 : Int) = (32680255533081651127161 : Int) * 1639138487439067290870649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH5) = N3.frac (32680255533081651127161) (18030523361829740199577139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18030523361829740199577139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162274710256467661796194251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18030523361829740199577139 + (32680255533081651127161 : Int) * 9) * (162274710256467661796194251 : Int) = (18324645661627475059721588 : Int) * 9 * 18030523361829740199577139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH5)) = N3.frac (18324645661627475059721588) (162274710256467661796194251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162274710256467661796194251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162274710256467661796194251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18324645661627475059721588 : Int) * 162274710256467661796194251 = (18324645661627475059721588 : Int) * 162274710256467661796194251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH5)) = q11EdgeS000G022082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 4 1 q11EdgeS000G022082E2LogH5 q11EdgeS000G022082E2LogH4 q11EdgeS000G022082E2LogH5_exact hBridge32
theorem q11EdgeS000G022082E2LogH3_exact : hsum (q11EdgeS000G022082E2LogY ^ 2) 3 3 = q11EdgeS000G022082E2LogH3 := by
  have hBridge1 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt2 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge6 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge8 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E2LogH3 = N3.frac (4288614314901991052209793787224747714087330673025) (29554524791044366947796480265534788041704946493211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E2LogH4 = N3.frac (18324645661627475059721588) (162274710256467661796194251) := rfl
  have hInt19 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162274710256467661796194251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29554524791044366947796480265534788041704946493211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32680255533081651127161 : Int) * (18324645661627475059721588 : Int) * (29554524791044366947796480265534788041704946493211 : Int) = (66539344752795773953153749291206565272338316852 : Int) * 1639138487439067290870649 * 162274710256467661796194251 := rfl
  have hBridge23 : ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH4) = N3.frac (66539344752795773953153749291206565272338316852) (29554524791044366947796480265534788041704946493211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29554524791044366947796480265534788041704946493211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29554524791044366947796480265534788041704946493211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29554524791044366947796480265534788041704946493211 + (66539344752795773953153749291206565272338316852 : Int) * 7) * (29554524791044366947796480265534788041704946493211 : Int) = (4288614314901991052209793787224747714087330673025 : Int) * 7 * 29554524791044366947796480265534788041704946493211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH4)) = N3.frac (4288614314901991052209793787224747714087330673025) (29554524791044366947796480265534788041704946493211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29554524791044366947796480265534788041704946493211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29554524791044366947796480265534788041704946493211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4288614314901991052209793787224747714087330673025 : Int) * 29554524791044366947796480265534788041704946493211 = (4288614314901991052209793787224747714087330673025 : Int) * 29554524791044366947796480265534788041704946493211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH4)) = q11EdgeS000G022082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 3 2 q11EdgeS000G022082E2LogH4 q11EdgeS000G022082E2LogH3 q11EdgeS000G022082E2LogH4_exact hBridge32
theorem q11EdgeS000G022082E2LogH2_exact : hsum (q11EdgeS000G022082E2LogY ^ 2) 2 4 = q11EdgeS000G022082E2LogH2 := by
  have hBridge1 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt2 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge6 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge8 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E2LogH2 = N3.frac (49144724121442024759804545330008593078306845757827304615874363227495324064) (242219795314864399608286072833533049085024182141006149109242635637788319695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E2LogH3 = N3.frac (4288614314901991052209793787224747714087330673025) (29554524791044366947796480265534788041704946493211) := rfl
  have hInt19 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29554524791044366947796480265534788041704946493211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48443959062972879921657214566706609817004836428201229821848527127557663939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32680255533081651127161 : Int) * (4288614314901991052209793787224747714087330673025 : Int) * (48443959062972879921657214566706609817004836428201229821848527127557663939 : Int) = (140153011693828967629466152660396652260401865925214958805167219987532025 : Int) * 1639138487439067290870649 * 29554524791044366947796480265534788041704946493211 := rfl
  have hBridge23 : ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH3) = N3.frac (140153011693828967629466152660396652260401865925214958805167219987532025) (48443959062972879921657214566706609817004836428201229821848527127557663939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48443959062972879921657214566706609817004836428201229821848527127557663939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242219795314864399608286072833533049085024182141006149109242635637788319695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48443959062972879921657214566706609817004836428201229821848527127557663939 + (140153011693828967629466152660396652260401865925214958805167219987532025 : Int) * 5) * (242219795314864399608286072833533049085024182141006149109242635637788319695 : Int) = (49144724121442024759804545330008593078306845757827304615874363227495324064 : Int) * 5 * 48443959062972879921657214566706609817004836428201229821848527127557663939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH3)) = N3.frac (49144724121442024759804545330008593078306845757827304615874363227495324064) (242219795314864399608286072833533049085024182141006149109242635637788319695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242219795314864399608286072833533049085024182141006149109242635637788319695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242219795314864399608286072833533049085024182141006149109242635637788319695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49144724121442024759804545330008593078306845757827304615874363227495324064 : Int) * 242219795314864399608286072833533049085024182141006149109242635637788319695 = (49144724121442024759804545330008593078306845757827304615874363227495324064 : Int) * 242219795314864399608286072833533049085024182141006149109242635637788319695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH3)) = q11EdgeS000G022082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 2 3 q11EdgeS000G022082E2LogH3 q11EdgeS000G022082E2LogH2 q11EdgeS000G022082E2LogH3_exact hBridge32
theorem q11EdgeS000G022082E2LogH1_exact : hsum (q11EdgeS000G022082E2LogY ^ 2) 1 5 = q11EdgeS000G022082E2LogH1 := by
  have hBridge1 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt2 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge6 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge8 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E2LogH1 = N3.frac (401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967) (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E2LogH2 = N3.frac (49144724121442024759804545330008593078306845757827304615874363227495324064) (242219795314864399608286072833533049085024182141006149109242635637788319695) := rfl
  have hInt19 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242219795314864399608286072833533049085024182141006149109242635637788319695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397031788920207309908230057312107767140039910286662502798565558414832567068888732062542039304132055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32680255533081651127161 : Int) * (49144724121442024759804545330008593078306845757827304615874363227495324064 : Int) * (397031788920207309908230057312107767140039910286662502798565558414832567068888732062542039304132055 : Int) = (1606062142391527015713857615289914746297129118691672886424953769158474441865252169188682567302304 : Int) * 1639138487439067290870649 * 242219795314864399608286072833533049085024182141006149109242635637788319695 := rfl
  have hBridge23 : ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH2) = N3.frac (1606062142391527015713857615289914746297129118691672886424953769158474441865252169188682567302304) (397031788920207309908230057312107767140039910286662502798565558414832567068888732062542039304132055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397031788920207309908230057312107767140039910286662502798565558414832567068888732062542039304132055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 397031788920207309908230057312107767140039910286662502798565558414832567068888732062542039304132055 + (1606062142391527015713857615289914746297129118691672886424953769158474441865252169188682567302304 : Int) * 3) * (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 : Int) = (401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967 : Int) * 3 * 397031788920207309908230057312107767140039910286662502798565558414832567068888732062542039304132055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH2)) = N3.frac (401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967) (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967 : Int) * 1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 = (401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967 : Int) * 1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH2)) = q11EdgeS000G022082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 1 4 q11EdgeS000G022082E2LogH2 q11EdgeS000G022082E2LogH1 q11EdgeS000G022082E2LogH2_exact hBridge32
theorem q11EdgeS000G022082E2LogH0_exact : hsum (q11EdgeS000G022082E2LogY ^ 2) 0 6 = q11EdgeS000G022082E2LogH0 := by
  have hBridge1 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt2 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge6 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge8 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E2LogH0 = N3.frac (655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924) (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E2LogH1 = N3.frac (401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967) (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165) := rfl
  have hInt19 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32680255533081651127161 : Int) * (401849975347381890955371630157977511378931297642737521457840419722307990394484488570108087006038967 : Int) * (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) = (4377519960105000714131673388822766638360310294572040728909801834591232706943551447436018829438810100730332983489812694229 : Int) * 1639138487439067290870649 * 1191095366760621929724690171936323301420119730859987508395696675244497701206666196187626117912396165 := rfl
  have hBridge23 : ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH1) = N3.frac (4377519960105000714131673388822766638360310294572040728909801834591232706943551447436018829438810100730332983489812694229) (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 + (4377519960105000714131673388822766638360310294572040728909801834591232706943551447436018829438810100730332983489812694229 : Int) * 1) * (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) = (655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924 : Int) * 1 * 650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH1)) = N3.frac (655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924) (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924 : Int) * 650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 = (655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924 : Int) * 650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082E2LogY ^ 2) * q11EdgeS000G022082E2LogH1)) = q11EdgeS000G022082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 0 5 q11EdgeS000G022082E2LogH1 q11EdgeS000G022082E2LogH0 q11EdgeS000G022082E2LogH1_exact hBridge32
theorem q11EdgeS000G022082E2LogP0_exact : (q11EdgeS000G022082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082E2LogP0 := by
  have hBridge1 : q11EdgeS000G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082E2LogP1_exact : (q11EdgeS000G022082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082E2LogP1 := by
  have hBridge1 : q11EdgeS000G022082E2LogP1 = N3.frac (32680255533081651127161) (1639138487439067290870649) := rfl
  have hBridge2 : q11EdgeS000G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt4 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge8 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge10 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32680255533081651127161 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1 * 1639138487439067290870649 := rfl
  have hBridge15 : (q11EdgeS000G022082E2LogP0 * (q11EdgeS000G022082E2LogY ^ 2)) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32680255533081651127161 : Int) * 1639138487439067290870649 = (32680255533081651127161 : Int) * 1639138487439067290870649 := rfl
  have hBridge19 : (q11EdgeS000G022082E2LogP0 * (q11EdgeS000G022082E2LogY ^ 2)) = q11EdgeS000G022082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 0 q11EdgeS000G022082E2LogP0 q11EdgeS000G022082E2LogP1 q11EdgeS000G022082E2LogP0_exact hBridge19
theorem q11EdgeS000G022082E2LogP2_exact : (q11EdgeS000G022082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082E2LogP2 := by
  have hBridge1 : q11EdgeS000G022082E2LogP2 = N3.frac (1067999101707513873489364580570192661791919921) (2686774981004033358890589115048617094700449681201) := rfl
  have hBridge2 : q11EdgeS000G022082E2LogP1 = N3.frac (32680255533081651127161) (1639138487439067290870649) := rfl
  have hBridge3 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt4 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge8 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge10 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge9.trans hBridge8
  have hInt11 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2686774981004033358890589115048617094700449681201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32680255533081651127161 : Int) * (32680255533081651127161 : Int) * (2686774981004033358890589115048617094700449681201 : Int) = (1067999101707513873489364580570192661791919921 : Int) * 1639138487439067290870649 * 1639138487439067290870649 := rfl
  have hBridge15 : (q11EdgeS000G022082E2LogP1 * (q11EdgeS000G022082E2LogY ^ 2)) = N3.frac (1067999101707513873489364580570192661791919921) (2686774981004033358890589115048617094700449681201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2686774981004033358890589115048617094700449681201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2686774981004033358890589115048617094700449681201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1067999101707513873489364580570192661791919921 : Int) * 2686774981004033358890589115048617094700449681201 = (1067999101707513873489364580570192661791919921 : Int) * 2686774981004033358890589115048617094700449681201 := rfl
  have hBridge19 : (q11EdgeS000G022082E2LogP1 * (q11EdgeS000G022082E2LogY ^ 2)) = q11EdgeS000G022082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 1 q11EdgeS000G022082E2LogP1 q11EdgeS000G022082E2LogP2 q11EdgeS000G022082E2LogP1_exact hBridge19
theorem q11EdgeS000G022082E2LogP3_exact : (q11EdgeS000G022082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082E2LogP3 := by
  have hBridge1 : q11EdgeS000G022082E2LogP3 = N3.frac (34902483552903213342236422838346714804550614923867414012591900074281) (4403996278452079992877928596973328165182257857109202711077138829777969449) := rfl
  have hBridge2 : q11EdgeS000G022082E2LogP2 = N3.frac (1067999101707513873489364580570192661791919921) (2686774981004033358890589115048617094700449681201) := rfl
  have hBridge3 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt4 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge8 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge10 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge9.trans hBridge8
  have hInt11 : (2686774981004033358890589115048617094700449681201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403996278452079992877928596973328165182257857109202711077138829777969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1067999101707513873489364580570192661791919921 : Int) * (32680255533081651127161 : Int) * (4403996278452079992877928596973328165182257857109202711077138829777969449 : Int) = (34902483552903213342236422838346714804550614923867414012591900074281 : Int) * 2686774981004033358890589115048617094700449681201 * 1639138487439067290870649 := rfl
  have hBridge15 : (q11EdgeS000G022082E2LogP2 * (q11EdgeS000G022082E2LogY ^ 2)) = N3.frac (34902483552903213342236422838346714804550614923867414012591900074281) (4403996278452079992877928596973328165182257857109202711077138829777969449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403996278452079992877928596973328165182257857109202711077138829777969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403996278452079992877928596973328165182257857109202711077138829777969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34902483552903213342236422838346714804550614923867414012591900074281 : Int) * 4403996278452079992877928596973328165182257857109202711077138829777969449 = (34902483552903213342236422838346714804550614923867414012591900074281 : Int) * 4403996278452079992877928596973328165182257857109202711077138829777969449 := rfl
  have hBridge19 : (q11EdgeS000G022082E2LogP2 * (q11EdgeS000G022082E2LogY ^ 2)) = q11EdgeS000G022082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 2 q11EdgeS000G022082E2LogP2 q11EdgeS000G022082E2LogP3 q11EdgeS000G022082E2LogP2_exact hBridge19
theorem q11EdgeS000G022082E2LogP4_exact : (q11EdgeS000G022082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082E2LogP4 := by
  have hBridge1 : q11EdgeS000G022082E2LogP4 = N3.frac (1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241) (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401) := rfl
  have hBridge2 : q11EdgeS000G022082E2LogP3 = N3.frac (34902483552903213342236422838346714804550614923867414012591900074281) (4403996278452079992877928596973328165182257857109202711077138829777969449) := rfl
  have hBridge3 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt4 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge8 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge10 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge9.trans hBridge8
  have hInt11 : (4403996278452079992877928596973328165182257857109202711077138829777969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34902483552903213342236422838346714804550614923867414012591900074281 : Int) * (32680255533081651127161 : Int) * (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 : Int) = (1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241 : Int) * 4403996278452079992877928596973328165182257857109202711077138829777969449 * 1639138487439067290870649 := rfl
  have hBridge15 : (q11EdgeS000G022082E2LogP3 * (q11EdgeS000G022082E2LogY ^ 2)) = N3.frac (1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241) (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241 : Int) * 7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 = (1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241 : Int) * 7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 := rfl
  have hBridge19 : (q11EdgeS000G022082E2LogP3 * (q11EdgeS000G022082E2LogY ^ 2)) = q11EdgeS000G022082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 3 q11EdgeS000G022082E2LogP3 q11EdgeS000G022082E2LogP4 q11EdgeS000G022082E2LogP3_exact hBridge19
theorem q11EdgeS000G022082E2LogP5_exact : (q11EdgeS000G022082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082E2LogP5 := by
  have hBridge1 : q11EdgeS000G022082E2LogP5 = N3.frac (37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801) (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249) := rfl
  have hBridge2 : q11EdgeS000G022082E2LogP4 = N3.frac (1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241) (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401) := rfl
  have hBridge3 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt4 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge8 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge10 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge9.trans hBridge8
  have hInt11 : (7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1140622081248056563163914091400340249037087859101783394064017616628951135734936723276646241 : Int) * (32680255533081651127161 : Int) * (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 : Int) = (37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801 : Int) * 7218759798549223816513273769311050311637089277939318232701191971178773946707067855682582532802401 * 1639138487439067290870649 := rfl
  have hBridge15 : (q11EdgeS000G022082E2LogP4 * (q11EdgeS000G022082E2LogY ^ 2)) = N3.frac (37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801) (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801 : Int) * 11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 = (37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801 : Int) * 11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 := rfl
  have hBridge19 : (q11EdgeS000G022082E2LogP4 * (q11EdgeS000G022082E2LogY ^ 2)) = q11EdgeS000G022082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 4 q11EdgeS000G022082E2LogP4 q11EdgeS000G022082E2LogP5 q11EdgeS000G022082E2LogP4_exact hBridge19
theorem q11EdgeS000G022082E2LogP6_exact : (q11EdgeS000G022082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082E2LogP6 := by
  have hBridge1 : q11EdgeS000G022082E2LogP6 = N3.frac (1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961) (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601) := rfl
  have hBridge2 : q11EdgeS000G022082E2LogP5 = N3.frac (37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801) (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249) := rfl
  have hBridge3 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hInt4 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge8 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge10 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge9.trans hBridge8
  have hInt11 : (11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37275821081861909122433097011445654519640297387850974842616780039198352436578214509604456896706451563805503651801 : Int) * (32680255533081651127161 : Int) * (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 : Int) = (1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961 : Int) * 11832547017379920829818892814212325569740650333486425461290739114362814352058724307987987750237579979468358112165167628249 * 1639138487439067290870649 := rfl
  have hBridge15 : (q11EdgeS000G022082E2LogP5 * (q11EdgeS000G022082E2LogY ^ 2)) = N3.frac (1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961) (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961 : Int) * 19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 = (1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961 : Int) * 19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 := rfl
  have hBridge19 : (q11EdgeS000G022082E2LogP5 * (q11EdgeS000G022082E2LogY ^ 2)) = q11EdgeS000G022082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2LogY ^ 2) 5 q11EdgeS000G022082E2LogP5 q11EdgeS000G022082E2LogP6 q11EdgeS000G022082E2LogP5_exact hBridge19
def q11EdgeS000G022082E2LogPositive : QI := ⟨((-986889671451 : Rat) / 549755813888), ((-1973779342861 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082E2LogPositive_exact : logPos q11EdgeS000G022082E2LogArgument q11EdgeS000G022082E2LogK = q11EdgeS000G022082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082E2LogArgument q11EdgeS000G022082E2LogK q11EdgeS000G022082E2LogDown q11EdgeS000G022082E2LogUp q11EdgeS000G022082E2LogY q11EdgeS000G022082E2LogH0 q11EdgeS000G022082E2LogP6 q11EdgeS000G022082E2LogPositive
    q11EdgeS000G022082E2LogDown_exact q11EdgeS000G022082E2LogUp_exact q11EdgeS000G022082E2LogY_exact q11EdgeS000G022082E2LogH0_exact q11EdgeS000G022082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E2LogDown = N3.frac (730532625269) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082E2LogUp = N3.frac (1461065250539) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082E2LogY = N3.frac (180776811381) (1280288439157) := rfl
  have hBridge7 : q11EdgeS000G022082E2LogH0 = N3.frac (655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924) (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695) := rfl
  have hBridge8 : q11EdgeS000G022082E2LogP6 = N3.frac (1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961) (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (730532625269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730532625268 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1280288439157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280288439156 rfl
  have hInt15 : (0 : Int) * 1280288439157 ≤ (180776811381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180776811381 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G022082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180776811381 : Int) * (655167605916000646354170778170500672974096078636325441099900453124546022070173388386775345092505708971490029152574032247924 : Int) * (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 : Int) = (118439110717618188575842016087990592416571731106610747960648329392372488333033597778361742434609088547404732506637067098321568376823044 : Int) * 1280288439157 * 650790085955895645640039104781677906335735768341753400370990651289954789363229836939339326263066898870759696169084219553695 := rfl
  have hBridge21 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0) = N3.frac (118439110717618188575842016087990592416571731106610747960648329392372488333033597778361742434609088547404732506637067098321568376823044) (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (118439110717618188575842016087990592416571731106610747960648329392372488333033597778361742434609088547404732506637067098321568376823044 : Int) * (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 : Int) = (236878221435236377151684032175981184833143462213221495921296658784744976666067195556723484869218177094809465013274134196643136753646088 : Int) * 1 * 833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) = N3.frac (236878221435236377151684032175981184833143462213221495921296658784744976666067195556723484869218177094809465013274134196643136753646088) (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24831428852691322346742276086120054589087954416601453132996406284117043956532864390525988335899925535412731021645926973282780152356220224436586822635354924357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180776811381 : Int) * (1218183358160679314347523184363020626166077884088706291873866106158048228768942177554062676120697071960736635171346706148677853317666961 : Int) * (24831428852691322346742276086120054589087954416601453132996406284117043956532864390525988335899925535412731021645926973282780152356220224436586822635354924357 : Int) = (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141 : Int) * 1280288439157 * 19395183220619770496189704418801106580433771052331865255388987730303931052583024390857952210669948132162700224848615568871467024192506905577363601 := rfl
  have hBridge31 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) = N3.frac (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141) (24831428852691322346742276086120054589087954416601453132996406284117043956532864390525988335899925535412731021645926973282780152356220224436586822635354924357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1280288439157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (180776811381 : Int) * (180776811381 : Int) * (1639138487439067290870649 : Int) = (32680255533081651127161 : Int) * 1280288439157 * 1280288439157 := rfl
  have hBridge36 : (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) = N3.frac (32680255533081651127161) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G022082E2LogY ^ 2) = (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogY) := pow_two q11EdgeS000G022082E2LogY
  have hBridge38 : (q11EdgeS000G022082E2LogY ^ 2) = N3.frac (32680255533081651127161) (1639138487439067290870649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1639138487439067290870649 - (32680255533081651127161 : Int) * 1) * (1639138487439067290870649 : Int) = (1606458231905985639743488 : Int) * 1 * 1639138487439067290870649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2)) = N3.frac (1606458231905985639743488) (1639138487439067290870649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24831428852691322346742276086120054589087954416601453132996406284117043956532864390525988335899925535412731021645926973282780152356220224436586822635354924357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1639138487439067290870649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24336353270990264131772574776571690129808377364497261956589937835517502480785472282624261341150992304493200664923785598001154458893430380958406121356875792384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1606458231905985639743488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141 : Int) * 1639138487439067290870649 * (24336353270990264131772574776571690129808377364497261956589937835517502480785472282624261341150992304493200664923785598001154458893430380958406121356875792384 : Int) = (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141 : Int) * 24831428852691322346742276086120054589087954416601453132996406284117043956532864390525988335899925535412731021645926973282780152356220224436586822635354924357 * (1606458231905985639743488 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))) = N3.frac (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141) (24336353270990264131772574776571690129808377364497261956589937835517502480785472282624261341150992304493200664923785598001154458893430380958406121356875792384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24336353270990264131772574776571690129808377364497261956589937835517502480785472282624261341150992304493200664923785598001154458893430380958406121356875792384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141 : Int) * (12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 : Int) = (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141 : Int) * 1 * 24336353270990264131772574776571690129808377364497261956589937835517502480785472282624261341150992304493200664923785598001154458893430380958406121356875792384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2)))) = N3.frac (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141) (12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G022082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G022082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G022082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G022082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1461065250539 : Int) * 549755813888 - (730532625269 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G022082E2LogUp - q11EdgeS000G022082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1461065250538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (730532625269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1461065250538 : Int) = (1 : Int) * 1099511627776 * (730532625269 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G022082E2LogUp - q11EdgeS000G022082E2LogDown) / q11EdgeS000G022082E2LogDown) = N3.frac (1) (1461065250538) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((236878221435236377151684032175981184833143462213221495921296658784744976666067195556723484869218177094809465013274134196643136753646088 : Int) * 12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 - (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141 : Int) * 833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115) * (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) = (190267484379830127573009949151779464816443399431646751529235691569252307402760835644792729444586035683974728080446400088000181065604276052684595947010540764717 : Int) * 833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 * 12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) = N3.frac (190267484379830127573009949151779464816443399431646751529235691569252307402760835644792729444586035683974728080446400088000181065604276052684595947010540764717) (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G022082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((190267484379830127573009949151779464816443399431646751529235691569252307402760835644792729444586035683974728080446400088000181065604276052684595947010540764717 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560) * (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 : Int) = (-114574258294032141998762702829256674652841268259814563561115749654103737566582524876160535300480121558827544539572715194378327370007307643991967949340037865120466464212499299 : Int) * 669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) + ((q11EdgeS000G022082E2LogK : Rat) * L2.hi)) = N3.frac (-114574258294032141998762702829256674652841268259814563561115749654103737566582524876160535300480121558827544539572715194378327370007307643991967949340037865120466464212499299) (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((236878221435236377151684032175981184833143462213221495921296658784744976666067195556723484869218177094809465013274134196643136753646088 : Int) * 12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 + (220219303165686291500630605784118268367837574832459638398389826116182407227264197862586200331323347368085070534187154113195169231739865283672483141 : Int) * 833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115) * (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) = (190267484404054250921235441216848831452696408952108884760806251793075188275540900439791791209470517720420296290935757846760768018055744668175981128214513910227 : Int) * 833199023367323502498458437725377981954090788061439595113572925681855085906946233863318368112129897531117297275140387810479670702035115 * 12168176635495132065886287388285845064904188682248630978294968917758751240392736141312130670575496152246600332461892799000577229446715190479203060678437896192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) = N3.frac (190267484404054250921235441216848831452696408952108884760806251793075188275540900439791791209470517720420296290935757846760768018055744668175981128214513910227) (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1461065250538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((190267484404054250921235441216848831452696408952108884760806251793075188275540900439791791209470517720420296290935757846760768018055744668175981128214513910227 : Int) * 1461065250538 + (1 : Int) * 669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560) * (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) = (190267484404512306928457430879349062272593465088010490918648011831435799747094770019898236594900702696430240248798155278330257666625954873838456671199294587347 : Int) * 669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 * 1461065250538 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) + ((q11EdgeS000G022082E2LogUp - q11EdgeS000G022082E2LogDown) / q11EdgeS000G022082E2LogDown)) = N3.frac (190267484404512306928457430879349062272593465088010490918648011831435799747094770019898236594900702696430240248798155278330257666625954873838456671199294587347) (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G022082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((190267484404512306928457430879349062272593465088010490918648011831435799747094770019898236594900702696430240248798155278330257666625954873838456671199294587347 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560) * (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 : Int) = (-114574258291678265946148945612571732956004672431240296762607915086580304219285561733142222740877434822170209856250122263064739641900056368644357860319550859022761719395533981 : Int) * 669249714952232263623745806355721478569730377523674703806223290476731318221600487772167186881652288373563018285404103945031747619569335476356168337314084290560 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) + ((q11EdgeS000G022082E2LogUp - q11EdgeS000G022082E2LogDown) / q11EdgeS000G022082E2LogDown)) + ((q11EdgeS000G022082E2LogK : Rat) * L2.lo)) = N3.frac (-114574258291678265946148945612571732956004672431240296762607915086580304219285561733142222740877434822170209856250122263064739641900056368644357860319550859022761719395533981) (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1973779342902 : Int) * 63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 ≤ (-114574258294032141998762702829256674652841268259814563561115749654103737566582524876160535300480121558827544539572715194378327370007307643991967949340037865120466464212499299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7368670086591529373173740039386479695569848295471414971787270709956307270490285070342837579434023577888936619337835461899548479293361742693459170890095601295645791251070976 rfl
  have hInt114 : (-114574258294032141998762702829256674652841268259814563561115749654103737566582524876160535300480121558827544539572715194378327370007307643991967949340037865120466464212499299 : Int) * 1099511627776 < ((-1973779342902 : Int)+1) * 63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56455956354623247965211441993744307063780964380355106311002273441038119287203242892548472815010660295627433990460987317282098594411294426850395383983760398704354208748929023 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) + ((q11EdgeS000G022082E2LogK : Rat) * L2.hi))) = N3.frac (-1973779342902) 1099511627776 := root129_rdn_cert (-1973779342902 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1973779342861 : Int)-1) * 63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 < (-114574258291678265946148945612571732956004672431240296762607915086580304219285561733142222740877434822170209856250122263064739641900056368644357860319550859022761719395533981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42497702630298052566293850350615998683840882195471956886816689380903520004291098740185535446758175426879746253019129132415222797609864171215210462680037272435881765968543743 rfl
  have hInt118 : (-114574258291678265946148945612571732956004672431240296762607915086580304219285561733142222740877434822170209856250122263064739641900056368644357860319550859022761719395533981 : Int) * 1099511627776 ≤ (-1973779342861 : Int) * 63824626441214777338385182033130786759350812675826521282789544150994426557693527962891310394444683873516370609798822779181647073704656169543854554873856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21326923810916724772091331682514788075509930480354564395972854770090906553402429222705774947686508446636624356779693646766424276094791998328644092193818727564118234031456256 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) + ((q11EdgeS000G022082E2LogUp - q11EdgeS000G022082E2LogDown) / q11EdgeS000G022082E2LogDown)) + ((q11EdgeS000G022082E2LogK : Rat) * L2.lo))) = N3.frac (-1973779342861) 1099511627776 := root129_rup_cert (-1973779342861 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G022082E2LogPositive.lo = N3.frac (-986889671451) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G022082E2LogPositive.hi = N3.frac (-1973779342861) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1973779342902 : Int) * 549755813888 = (-986889671451 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) + ((q11EdgeS000G022082E2LogK : Rat) * L2.hi))) = q11EdgeS000G022082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1973779342861 : Int) * 1099511627776 = (-1973779342861 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082E2LogY * q11EdgeS000G022082E2LogP6) / ((1 : Rat) - (q11EdgeS000G022082E2LogY ^ 2))))) + ((q11EdgeS000G022082E2LogUp - q11EdgeS000G022082E2LogDown) / q11EdgeS000G022082E2LogDown)) + ((q11EdgeS000G022082E2LogK : Rat) * L2.lo))) = q11EdgeS000G022082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G022082E2LogValue : QI := ⟨((-986889671451 : Rat) / 549755813888), ((-1973779342861 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082E2LogValue_exact : logI q11EdgeS000G022082E2LogArgument = q11EdgeS000G022082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082E2LogArgument q11EdgeS000G022082E2LogK q11EdgeS000G022082E2LogPositive q11EdgeS000G022082E2LogValue q11EdgeS000G022082E2LogK_exact q11EdgeS000G022082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E2LogArgument = N3.frac (4155071462404325629227594604801482224332081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (4155071462404325629227594604801482224332081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4155071462404325629227594604801482224332080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082E2LogPositive.lo = N3.frac (-986889671451) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G022082E2LogPositive.hi = N3.frac (-1973779342861) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082E2LogValue.lo = N3.frac (-986889671451) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G022082E2LogValue.hi = N3.frac (-1973779342861) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-986889671451 : Int) * 549755813888 = (-986889671451 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G022082E2LogPositive.lo = q11EdgeS000G022082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1973779342861 : Int) * 1099511627776 = (-1973779342861 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082E2LogPositive.hi = q11EdgeS000G022082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082E2AtanMagnitude : Rat := ((2028797567619477957241 : Rat) / 197615515650000000000)
def q11EdgeS000G022082E2AtanReduced : Rat := ((197615515650000000000 : Rat) / 2028797567619477957241)
def q11EdgeS000G022082E2AtanRatio : Rat := ((197615515650000000000 : Rat) / 2028797567619477957241)
def q11EdgeS000G022082E2AtanDown : Rat := ((13387274361 : Rat) / 137438953472)
def q11EdgeS000G022082E2AtanUp : Rat := ((107098194889 : Rat) / 1099511627776)
def q11EdgeS000G022082E2AtanIndex : Nat := 0
theorem q11EdgeS000G022082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082E2AtanArgument = q11EdgeS000G022082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082E2AtanArgument = N3.frac (2028797567619477957241) (197615515650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (0 : Int) * 197615515650000000000 ≤ (2028797567619477957241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028797567619477957241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082E2AtanMagnitude = N3.frac (2028797567619477957241) (197615515650000000000) := rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2028797567619477957241 : Int) * 197615515650000000000 = (2028797567619477957241 : Int) * 197615515650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082E2AtanArgument = q11EdgeS000G022082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082E2AtanMagnitude = q11EdgeS000G022082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G022082E2AtanMagnitude = N3.frac (2028797567619477957241) (197615515650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (1 : Int) * 197615515650000000000 < (2028797567619477957241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1831182051969477957240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197615515650000000000 * (2028797567619477957241 : Int) = (197615515650000000000 : Int) * 1 * (2028797567619477957241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082E2AtanMagnitude) = N3.frac (197615515650000000000) (2028797567619477957241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082E2AtanReduced = N3.frac (197615515650000000000) (2028797567619477957241) := rfl
  have hInt14 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197615515650000000000 : Int) * 2028797567619477957241 = (197615515650000000000 : Int) * 2028797567619477957241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082E2AtanMagnitude) = q11EdgeS000G022082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082E2AtanIndex_exact : atIdx q11EdgeS000G022082E2AtanReduced = q11EdgeS000G022082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G022082E2AtanReduced = N3.frac (197615515650000000000) (2028797567619477957241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2028797567619477957241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028797567619477957240 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197615515650000000000 : Int) * 8 < (1 : Int) * 2028797567619477957241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447873442419477957240 rfl
  have hBridge13 : q11EdgeS000G022082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082E2AtanIndex]
theorem q11EdgeS000G022082E2AtanRatio_exact : (q11EdgeS000G022082E2AtanReduced - (q11EdgeS000G022082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082E2AtanReduced * ((q11EdgeS000G022082E2AtanIndex : Rat) / 4)) = q11EdgeS000G022082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G022082E2AtanReduced = N3.frac (197615515650000000000) (2028797567619477957241) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197615515650000000000 : Int) * 1 - (0 : Int) * 2028797567619477957241) * (2028797567619477957241 : Int) = (197615515650000000000 : Int) * 2028797567619477957241 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082E2AtanReduced - ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (197615515650000000000) (2028797567619477957241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197615515650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2028797567619477957241 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082E2AtanReduced * ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082E2AtanReduced * ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197615515650000000000 : Int) * 1 * (2028797567619477957241 : Int) = (197615515650000000000 : Int) * 2028797567619477957241 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082E2AtanReduced - ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082E2AtanReduced * ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197615515650000000000) (2028797567619477957241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082E2AtanRatio = N3.frac (197615515650000000000) (2028797567619477957241) := rfl
  have hInt35 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2028797567619477957241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197615515650000000000 : Int) * 2028797567619477957241 = (197615515650000000000 : Int) * 2028797567619477957241 := rfl
  have hBridge38 : ((q11EdgeS000G022082E2AtanReduced - ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082E2AtanReduced * ((q11EdgeS000G022082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082E2AtanDown_exact : rdn q11EdgeS000G022082E2AtanRatio = q11EdgeS000G022082E2AtanDown := by
  have hBridge1 : q11EdgeS000G022082E2AtanRatio = N3.frac (197615515650000000000) (2028797567619477957241) := rfl
  have hInt2 : 0 < (2028797567619477957241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107098194888 : Int) * 2028797567619477957241 ≤ (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 913894204983251215992 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 < ((107098194888 : Int)+1) * 2028797567619477957241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114903362636226741248 rfl
  have hBridge5 : (rdn q11EdgeS000G022082E2AtanRatio) = N3.frac (107098194888) 1099511627776 := root129_rdn_cert (107098194888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107098194888 : Int) * 137438953472 = (13387274361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082E2AtanRatio) = q11EdgeS000G022082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082E2AtanUp_exact : rup q11EdgeS000G022082E2AtanRatio = q11EdgeS000G022082E2AtanUp := by
  have hBridge1 : q11EdgeS000G022082E2AtanRatio = N3.frac (197615515650000000000) (2028797567619477957241) := rfl
  have hInt2 : 0 < (2028797567619477957241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107098194889 : Int)-1) * 2028797567619477957241 < (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913894204983251215991 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 ≤ (107098194889 : Int) * 2028797567619477957241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1114903362636226741249 rfl
  have hBridge5 : (rup q11EdgeS000G022082E2AtanRatio) = N3.frac (107098194889) 1099511627776 := root129_rup_cert (107098194889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082E2AtanUp = N3.frac (107098194889) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107098194889 : Int) * 1099511627776 = (107098194889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082E2AtanRatio) = q11EdgeS000G022082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082E2AtanH0 : Rat := ((922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G022082E2AtanH1 : Rat := ((48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G022082E2AtanH2 : Rat := ((515487612565939920769772666468751842173164024902427855341373997726253 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G022082E2AtanH3 : Rat := ((3896192412601736379747929540592434519773388711 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G022082E2AtanH4 : Rat := ((206171153212914197777735 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G022082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082E2AtanP1 : Rat := ((179219114816687958321 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G022082E2AtanP2 : Rat := ((32119491115677181276496316454523433139041 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G022082E2AtanP3 : Rat := ((5756426766114137559962954471273296248939026885048946405910161 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G022082E2AtanP4 : Rat := ((1031661709530065379212794163863824605133642197114453650667855818412274314838399681 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G022082E2AtanP5 : Rat := ((184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G022082E2AtanP6 : Rat := ((33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G022082E2AtanH6_exact : hsum (-q11EdgeS000G022082E2AtanDown ^ 2) 6 0 = q11EdgeS000G022082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge8 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (-179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082E2AtanH5_exact : hsum (-q11EdgeS000G022082E2AtanDown ^ 2) 5 1 = q11EdgeS000G022082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge8 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (-179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-179219114816687958321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH6)) = q11EdgeS000G022082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E2AtanDown ^ 2) 5 0 q11EdgeS000G022082E2AtanH6 q11EdgeS000G022082E2AtanH5 q11EdgeS000G022082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7f57aae26b371c4 : q11EdgeS000G022082E2AtanH4 = N3.frac (206171153212914197777735) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanH4_exact : hsum (-q11EdgeS000G022082E2AtanDown ^ 2) 4 2 = q11EdgeS000G022082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge8 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (-179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E2AtanH4 = N3.frac (206171153212914197777735) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7f57aae26b371c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-179219114816687958321 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-179219114816687958321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH5) = N3.frac (-179219114816687958321) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-179219114816687958321 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206171153212914197777735 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH5)) = N3.frac (206171153212914197777735) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206171153212914197777735 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206171153212914197777735 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH5)) = q11EdgeS000G022082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E2AtanDown ^ 2) 4 1 q11EdgeS000G022082E2AtanH5 q11EdgeS000G022082E2AtanH4 q11EdgeS000G022082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6811366ca992424a : q11EdgeS000G022082E2AtanH3 = N3.frac (3896192412601736379747929540592434519773388711) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanH3_exact : hsum (-q11EdgeS000G022082E2AtanDown ^ 2) 3 3 = q11EdgeS000G022082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge8 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (-179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E2AtanH3 = N3.frac (3896192412601736379747929540592434519773388711) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6811366ca992424a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E2AtanH4 = N3.frac (206171153212914197777735) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7f57aae26b371c4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-179219114816687958321 : Int) * (206171153212914197777735 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-4105534619950470451765267913382443611309215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH4) = N3.frac (-4105534619950470451765267913382443611309215) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-4105534619950470451765267913382443611309215 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3896192412601736379747929540592434519773388711 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH4)) = N3.frac (3896192412601736379747929540592434519773388711) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3896192412601736379747929540592434519773388711 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3896192412601736379747929540592434519773388711 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH4)) = q11EdgeS000G022082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E2AtanDown ^ 2) 3 2 q11EdgeS000G022082E2AtanH4 q11EdgeS000G022082E2AtanH3 q11EdgeS000G022082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_214e69aa3f0cca5d : q11EdgeS000G022082E2AtanH2 = N3.frac (515487612565939920769772666468751842173164024902427855341373997726253) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanH2_exact : hsum (-q11EdgeS000G022082E2AtanDown ^ 2) 2 4 = q11EdgeS000G022082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge8 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (-179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E2AtanH2 = N3.frac (515487612565939920769772666468751842173164024902427855341373997726253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_214e69aa3f0cca5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E2AtanH3 = N3.frac (3896192412601736379747929540592434519773388711) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6811366ca992424a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-179219114816687958321 : Int) * (3896192412601736379747929540592434519773388711 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-698272155341979055513474791275209658870201046295632983974099914231 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH3) = N3.frac (-698272155341979055513474791275209658870201046295632983974099914231) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-698272155341979055513474791275209658870201046295632983974099914231 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (515487612565939920769772666468751842173164024902427855341373997726253 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH3)) = N3.frac (515487612565939920769772666468751842173164024902427855341373997726253) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (515487612565939920769772666468751842173164024902427855341373997726253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (515487612565939920769772666468751842173164024902427855341373997726253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH3)) = q11EdgeS000G022082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E2AtanDown ^ 2) 2 3 q11EdgeS000G022082E2AtanH3 q11EdgeS000G022082E2AtanH2 q11EdgeS000G022082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dadffa4ca4f9f8e3 : q11EdgeS000G022082E2AtanH1 = N3.frac (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanH1_exact : hsum (-q11EdgeS000G022082E2AtanDown ^ 2) 1 5 = q11EdgeS000G022082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge8 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (-179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E2AtanH1 = N3.frac (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dadffa4ca4f9f8e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E2AtanH2 = N3.frac (515487612565939920769772666468751842173164024902427855341373997726253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_214e69aa3f0cca5d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-179219114816687958321 : Int) * (515487612565939920769772666468751842173164024902427855341373997726253 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-92385233623035545023832993143761355509819329849296007917411821829882541881773258831501213 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH2) = N3.frac (-92385233623035545023832993143761355509819329849296007917411821829882541881773258831501213) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-92385233623035545023832993143761355509819329849296007917411821829882541881773258831501213 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH2)) = N3.frac (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH2)) = q11EdgeS000G022082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E2AtanDown ^ 2) 1 4 q11EdgeS000G022082E2AtanH2 q11EdgeS000G022082E2AtanH1 q11EdgeS000G022082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed8cc59ce6cf7526 : q11EdgeS000G022082E2AtanH0 = N3.frac (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanH0_exact : hsum (-q11EdgeS000G022082E2AtanDown ^ 2) 0 6 = q11EdgeS000G022082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge8 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (-179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E2AtanH0 = N3.frac (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ed8cc59ce6cf7526
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E2AtanH1 = N3.frac (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dadffa4ca4f9f8e3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-179219114816687958321 : Int) * (48739022479679464815762975397919377933771500233038703007179894097100152399909969716043495721 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2911654821946269815921986171904775717437536088770071987104490109134583332166187214138856120062971277471729948147 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH1) = N3.frac (-2911654821946269815921986171904775717437536088770071987104490109134583332166187214138856120062971277471729948147) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2911654821946269815921986171904775717437536088770071987104490109134583332166187214138856120062971277471729948147 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH1)) = N3.frac (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082E2AtanDown ^ 2)) * q11EdgeS000G022082E2AtanH1)) = q11EdgeS000G022082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E2AtanDown ^ 2) 0 5 q11EdgeS000G022082E2AtanH1 q11EdgeS000G022082E2AtanH0 q11EdgeS000G022082E2AtanH1_exact hBridge33
theorem q11EdgeS000G022082E2AtanP0_exact : (q11EdgeS000G022082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_61700423826362c1 : q11EdgeS000G022082E2AtanP1 = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanP1_exact : (q11EdgeS000G022082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G022082E2AtanP1 = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_61700423826362c1
  have hBridge2 : q11EdgeS000G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge10 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (179219114816687958321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E2AtanP0 * (q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179219114816687958321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (179219114816687958321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E2AtanP0 * (q11EdgeS000G022082E2AtanDown ^ 2)) = q11EdgeS000G022082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2AtanDown ^ 2) 0 q11EdgeS000G022082E2AtanP0 q11EdgeS000G022082E2AtanP1 q11EdgeS000G022082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a42e5dcedbce8648 : q11EdgeS000G022082E2AtanP2 = N3.frac (32119491115677181276496316454523433139041) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanP2_exact : (q11EdgeS000G022082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G022082E2AtanP2 = N3.frac (32119491115677181276496316454523433139041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a42e5dcedbce8648
  have hBridge2 : q11EdgeS000G022082E2AtanP1 = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_61700423826362c1
  have hBridge3 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge10 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179219114816687958321 : Int) * (179219114816687958321 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (32119491115677181276496316454523433139041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E2AtanP1 * (q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (32119491115677181276496316454523433139041) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32119491115677181276496316454523433139041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (32119491115677181276496316454523433139041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E2AtanP1 * (q11EdgeS000G022082E2AtanDown ^ 2)) = q11EdgeS000G022082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2AtanDown ^ 2) 1 q11EdgeS000G022082E2AtanP1 q11EdgeS000G022082E2AtanP2 q11EdgeS000G022082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7cb35cda43f1cadd : q11EdgeS000G022082E2AtanP3 = N3.frac (5756426766114137559962954471273296248939026885048946405910161) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanP3_exact : (q11EdgeS000G022082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G022082E2AtanP3 = N3.frac (5756426766114137559962954471273296248939026885048946405910161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7cb35cda43f1cadd
  have hBridge2 : q11EdgeS000G022082E2AtanP2 = N3.frac (32119491115677181276496316454523433139041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a42e5dcedbce8648
  have hBridge3 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge10 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32119491115677181276496316454523433139041 : Int) * (179219114816687958321 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5756426766114137559962954471273296248939026885048946405910161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E2AtanP2 * (q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (5756426766114137559962954471273296248939026885048946405910161) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5756426766114137559962954471273296248939026885048946405910161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5756426766114137559962954471273296248939026885048946405910161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E2AtanP2 * (q11EdgeS000G022082E2AtanDown ^ 2)) = q11EdgeS000G022082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2AtanDown ^ 2) 2 q11EdgeS000G022082E2AtanP2 q11EdgeS000G022082E2AtanP3 q11EdgeS000G022082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b336dec46182415 : q11EdgeS000G022082E2AtanP4 = N3.frac (1031661709530065379212794163863824605133642197114453650667855818412274314838399681) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanP4_exact : (q11EdgeS000G022082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G022082E2AtanP4 = N3.frac (1031661709530065379212794163863824605133642197114453650667855818412274314838399681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4b336dec46182415
  have hBridge2 : q11EdgeS000G022082E2AtanP3 = N3.frac (5756426766114137559962954471273296248939026885048946405910161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7cb35cda43f1cadd
  have hBridge3 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge10 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5756426766114137559962954471273296248939026885048946405910161 : Int) * (179219114816687958321 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1031661709530065379212794163863824605133642197114453650667855818412274314838399681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E2AtanP3 * (q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (1031661709530065379212794163863824605133642197114453650667855818412274314838399681) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1031661709530065379212794163863824605133642197114453650667855818412274314838399681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1031661709530065379212794163863824605133642197114453650667855818412274314838399681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E2AtanP3 * (q11EdgeS000G022082E2AtanDown ^ 2)) = q11EdgeS000G022082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2AtanDown ^ 2) 3 q11EdgeS000G022082E2AtanP3 q11EdgeS000G022082E2AtanP4 q11EdgeS000G022082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72c4a8b7c3e566e9 : q11EdgeS000G022082E2AtanP5 = N3.frac (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanP5_exact : (q11EdgeS000G022082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G022082E2AtanP5 = N3.frac (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_72c4a8b7c3e566e9
  have hBridge2 : q11EdgeS000G022082E2AtanP4 = N3.frac (1031661709530065379212794163863824605133642197114453650667855818412274314838399681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4b336dec46182415
  have hBridge3 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge10 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1031661709530065379212794163863824605133642197114453650667855818412274314838399681 : Int) * (179219114816687958321 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E2AtanP4 * (q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E2AtanP4 * (q11EdgeS000G022082E2AtanDown ^ 2)) = q11EdgeS000G022082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2AtanDown ^ 2) 4 q11EdgeS000G022082E2AtanP4 q11EdgeS000G022082E2AtanP5 q11EdgeS000G022082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee55239086a7d7b0 : q11EdgeS000G022082E2AtanP6 = N3.frac (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanP6_exact : (q11EdgeS000G022082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G022082E2AtanP6 = N3.frac (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ee55239086a7d7b0
  have hBridge2 : q11EdgeS000G022082E2AtanP5 = N3.frac (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_72c4a8b7c3e566e9
  have hBridge3 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13387274361 : Int) * (13387274361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (179219114816687958321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E2AtanDown ^ 2) = (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanDown) := pow_two q11EdgeS000G022082E2AtanDown
  have hBridge10 : (q11EdgeS000G022082E2AtanDown ^ 2) = N3.frac (179219114816687958321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184893498372249368858652630426988962271022439596904001178694417578908815872215874038264424526867695601 : Int) * (179219114816687958321 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E2AtanP5 * (q11EdgeS000G022082E2AtanDown ^ 2)) = N3.frac (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E2AtanP5 * (q11EdgeS000G022082E2AtanDown ^ 2)) = q11EdgeS000G022082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E2AtanDown ^ 2) 5 q11EdgeS000G022082E2AtanP5 q11EdgeS000G022082E2AtanP6 q11EdgeS000G022082E2AtanP5_exact hBridge19
def q11EdgeS000G022082E2AtanSeries : QI := ⟨((3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Rat) / (5005 * 2 ^ 481)), ((3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G022082E2AtanShifted : QI := ⟨((3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Rat) / (5005 * 2 ^ 481)), ((3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G022082E2AtanPositive : QI := ⟨((878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571 : Rat) / (95462799072265625 * 2 ^ 481)), ((878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G022082E2AtanValue : QI := ⟨((1620347424179 : Rat) / 1099511627776), ((1620347424181 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6719f9bbe88c87bd : q11EdgeS000G022082E2AtanSeries.lo = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_033f5a041ab97bdd : q11EdgeS000G022082E2AtanSeries.hi = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanSeries_exact : atser q11EdgeS000G022082E2AtanRatio = q11EdgeS000G022082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082E2AtanRatio q11EdgeS000G022082E2AtanDown q11EdgeS000G022082E2AtanUp q11EdgeS000G022082E2AtanH0 q11EdgeS000G022082E2AtanP6 q11EdgeS000G022082E2AtanSeries
    q11EdgeS000G022082E2AtanDown_exact q11EdgeS000G022082E2AtanUp_exact q11EdgeS000G022082E2AtanH0_exact q11EdgeS000G022082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E2AtanDown = N3.frac (13387274361) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G022082E2AtanUp = N3.frac (107098194889) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082E2AtanH0 = N3.frac (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ed8cc59ce6cf7526
  have hBridge7 : q11EdgeS000G022082E2AtanP6 = N3.frac (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ee55239086a7d7b0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (13387274361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13387274361 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13387274361 : Int) * (922977773010809741947226844306323453955151551992845953840537902507723502729017045536989837003148242205838314990093 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (12356156676400491034219136147832982805306764415863185093272022544690364452561283424449313522029815539164437358778313987905573 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanH0) = N3.frac (12356156676400491034219136147832982805306764415863185093272022544690364452561283424449313522029815539164437358778313987905573) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13387274361 : Int) * (33136449113635267766366389556348258284365847551399467889872644150501784444286918907581053259901779898008492243670803045921 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (443606735633550595674046505039839202917296758068884726151134820591289164175750902419145962835658567406874283173961506140938908931481 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanP6) = N3.frac (443606735633550595674046505039839202917296758068884726151134820591289164175750902419145962835658567406874283173961506140938908931481) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (443606735633550595674046505039839202917296758068884726151134820591289164175750902419145962835658567406874283173961506140938908931481 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (443606735633550595674046505039839202917296758068884726151134820591289164175750902419145962835658567406874283173961506140938908931481 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanP6) / (13 : Rat)) = N3.frac (443606735633550595674046505039839202917296758068884726151134820591289164175750902419145962835658567406874283173961506140938908931481) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12356156676400491034219136147832982805306764415863185093272022544690364452561283424449313522029815539164437358778313987905573 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (443606735633550595674046505039839202917296758068884726151134820591289164175750902419145962835658567406874283173961506140938908931481 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanH0) - ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanP6) / (13 : Rat))) = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12356156676400491034219136147832982805306764415863185093272022544690364452561283424449313522029815539164437358778313987905573 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (443606735633550595674046505039839202917296758068884726151134820591289164175750902419145962835658567406874283173961506140938908931481 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3034215607577593721238890255098137705061602224480920031697727102298425629543431057477320300949210573856200696150070372113022983476623789014763666201 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanH0) + ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanP6) / (13 : Rat))) = N3.frac (3034215607577593721238890255098137705061602224480920031697727102298425629543431057477320300949210573856200696150070372113022983476623789014763666201) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((107098194889 : Int) * 137438953472 - (13387274361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G022082E2AtanUp - q11EdgeS000G022082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3034215607577593721238890255098137705061602224480920031697727102298425629543431057477320300949210573856200696150070372113022983476623789014763666201 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanH0) + ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G022082E2AtanUp - q11EdgeS000G022082E2AtanDown)) = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082E2AtanSeries.lo = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6719f9bbe88c87bd
  have hBridge52 : q11EdgeS000G022082E2AtanSeries.hi = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_033f5a041ab97bdd
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanH0) - ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanP6) / (13 : Rat))) = q11EdgeS000G022082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanH0) + ((q11EdgeS000G022082E2AtanDown * q11EdgeS000G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G022082E2AtanUp - q11EdgeS000G022082E2AtanDown)) = q11EdgeS000G022082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b48486d77c4d6966 : q11EdgeS000G022082E2AtanShifted.lo = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c81e67046ad0cad : q11EdgeS000G022082E2AtanShifted.hi = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanShifted_exact : atanS q11EdgeS000G022082E2AtanReduced = q11EdgeS000G022082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082E2AtanReduced q11EdgeS000G022082E2AtanRatio q11EdgeS000G022082E2AtanIndex q11EdgeS000G022082E2AtanSeries q11EdgeS000G022082E2AtanShifted
    q11EdgeS000G022082E2AtanIndex_exact q11EdgeS000G022082E2AtanRatio_exact q11EdgeS000G022082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E2AtanSeries.lo = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6719f9bbe88c87bd
  have hBridge5 : q11EdgeS000G022082E2AtanSeries.hi = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_033f5a041ab97bdd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082E2AtanSeries.lo) = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082E2AtanSeries.hi) = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082E2AtanShifted.lo = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b48486d77c4d6966
  have hBridge17 : q11EdgeS000G022082E2AtanShifted.hi = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2c81e67046ad0cad
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082E2AtanSeries.lo) = q11EdgeS000G022082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082E2AtanSeries.hi) = q11EdgeS000G022082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_da1dad30f4c43b8b : q11EdgeS000G022082E2AtanPositive.lo = N3.frac (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b48b9d8497a4ba4d : q11EdgeS000G022082E2AtanPositive.hi = N3.frac (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E2AtanPositive_exact : atanP q11EdgeS000G022082E2AtanMagnitude = q11EdgeS000G022082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082E2AtanMagnitude q11EdgeS000G022082E2AtanReduced q11EdgeS000G022082E2AtanShifted q11EdgeS000G022082E2AtanPositive
    q11EdgeS000G022082E2AtanReduced_exact q11EdgeS000G022082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E2AtanMagnitude = N3.frac (2028797567619477957241) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (1 : Int) * 197615515650000000000 < (2028797567619477957241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1831182051969477957240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082E2AtanShifted.lo = N3.frac (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b48486d77c4d6966
  have hBridge24 : q11EdgeS000G022082E2AtanShifted.hi = N3.frac (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2c81e67046ad0cad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3034215607606014251044355196404382749268473026781232336465227312389901086159830273391441836935519841112625591819067375399268000824728013086257543961 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082E2AtanShifted.hi) = N3.frac (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3034215607577252144052452421139468689252721548294673713194014061059289255731575764820904972754347831464817239053167078914979033116895266054886425831 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082E2AtanShifted.lo) = N3.frac (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082E2AtanPositive.lo = N3.frac (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da1dad30f4c43b8b
  have hBridge46 : q11EdgeS000G022082E2AtanPositive.hi = N3.frac (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b48b9d8497a4ba4d
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082E2AtanShifted.hi) = q11EdgeS000G022082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082E2AtanShifted.lo) = q11EdgeS000G022082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082E2AtanValue_exact : atanI q11EdgeS000G022082E2AtanArgument = q11EdgeS000G022082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082E2AtanArgument q11EdgeS000G022082E2AtanMagnitude q11EdgeS000G022082E2AtanPositive q11EdgeS000G022082E2AtanValue
    q11EdgeS000G022082E2AtanMagnitude_exact q11EdgeS000G022082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E2AtanArgument = N3.frac (2028797567619477957241) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (0 : Int) * 197615515650000000000 ≤ (2028797567619477957241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028797567619477957241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082E2AtanPositive.lo = N3.frac (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da1dad30f4c43b8b
  have hBridge10 : q11EdgeS000G022082E2AtanPositive.hi = N3.frac (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b48b9d8497a4ba4d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1620347424179 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63957583817023736074344565618261635390621811106915265914839079547435958103374024932928021575822824450772489883976469053714889063058109781577108599329765873156096 rfl
  have hInt13 : (878355641633809344068810687344383183855655990607813214615985365495166897323853767483052915472983639227909758901360223935958692325583760771107851675220552268546571 : Int) * 1099511627776 < ((1620347424179 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 532064125408880389828399503867013532466423694570810740022740288392512526423944049434676502877637003569511544473576637162399808136757177539818091400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G022082E2AtanPositive.lo) = N3.frac (1620347424179) 1099511627776 := root129_rdn_cert (1620347424179 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1620347424181 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71120979890612498199289015917721800168436955902762072611320179943010124617471138679135150329722185045851902560656705713456433966809327548270787045711621990121471 rfl
  have hInt17 : (878355641634357937726268921944607287233883232502300721422815401436691281565506357555680683411771123948804184736478099409760082126808643822165443863345178021559797 : Int) * 1099511627776 ≤ (1620347424181 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 524900729335291627703455053567553367688608549774963933326259187996938359909846935688469374123737642974432131796896400502658263233005959773124412954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G022082E2AtanPositive.hi) = N3.frac (1620347424181) 1099511627776 := root129_rup_cert (1620347424181 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082E2AtanValue.lo = N3.frac (1620347424179) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082E2AtanValue.hi = N3.frac (1620347424181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620347424179 : Int) * 1099511627776 = (1620347424179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082E2AtanPositive.lo) = q11EdgeS000G022082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620347424181 : Int) * 1099511627776 = (1620347424181 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082E2AtanPositive.hi) = q11EdgeS000G022082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082E2 : EV := ⟨⟨((-782302990917 : Rat) / 1099511627776), ((-195575747727 : Rat) / 274877906944)⟩, ⟨((-986889671451 : Rat) / 1099511627776), ((-1973779342861 : Rat) / 2199023255552)⟩, ⟨((1620347424179 : Rat) / 1099511627776), ((1620347424181 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082E2AtU_exact : edge q11EdgeS000G022082E2U q11EdgeS000G022082Y = q11EdgeS000G022082E2 := by
  refine q11Edge082_exact q11EdgeS000G022082E2U q11EdgeS000G022082Y q11EdgeS000G022082E2LogArgument q11EdgeS000G022082E2AtanArgument q11EdgeS000G022082E2LogValue q11EdgeS000G022082E2AtanValue q11EdgeS000G022082E2
    q11EdgeS000G022082E2LogArgument_exact q11EdgeS000G022082E2AtanArgument_exact q11EdgeS000G022082E2LogValue_exact q11EdgeS000G022082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E2U = N3.frac (2028797567619477957241) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (2028797567619477957241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028797567619477957241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082E2LogValue.lo = N3.frac (-986889671451) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G022082E2LogValue.hi = N3.frac (-1973779342861) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-986889671451 : Int) * (1099511627776 : Int) = (-986889671451 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.lo) = N3.frac (-986889671451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1973779342861 : Int) * (2199023255552 : Int) = (-1973779342861 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.hi) = N3.frac (-1973779342861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082E2AtanValue.lo = N3.frac (1620347424179) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082E2AtanValue.hi = N3.frac (1620347424181) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-986889671451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2086401299227 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2086401299227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2028797567619477957241 : Int) * (-2086401299227 : Int) * (5499195712891510725453723729920000 : Int) = (-4232885880949856195539110352352707 : Int) * 5001489364887230045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4232885880949856195539110352352707) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1620347424179 : Int) * (8592493301392985508521443328 : Int) = (500321549627003692033359375 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.lo) = N3.frac (500321549627003692033359375) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4232885880949856195539110352352707 : Int) * 8592493301392985508521443328 + (500321549627003692033359375 : Int) * 5499195712891510725453723729920000) * (5499195712891510725453723729920000 : Int) = (-3912680089188573832637760352352707 : Int) * 5499195712891510725453723729920000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.lo)) = N3.frac (-3912680089188573832637760352352707) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1973779342861 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4172802598413 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4172802598413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2028797567619477957241 : Int) * (-4172802598413 : Int) * (10998391425783021450907447459840000 : Int) = (-8465771761816531690805822108458533 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8465771761816531690805822108458533) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1620347424181 : Int) * (8592493301392985508521443328 : Int) = (500321549627621240519765625 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.hi) = N3.frac (500321549627621240519765625) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8465771761816531690805822108458533 : Int) * 8592493301392985508521443328 + (500321549627621240519765625 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (-7825360178293176502940522108458533 : Int) * 10998391425783021450907447459840000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.hi)) = N3.frac (-7825360178293176502940522108458533) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499195712891510725453723729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-782302990917 : Int) * 5499195712891510725453723729920000 ≤ (-3912680089188573832637760352352707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2499181117529635013112936286650368 rfl
  have hInt80 : (-3912680089188573832637760352352707 : Int) * 1099511627776 < ((-782302990917 : Int)+1) * 5499195712891510725453723729920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000014595361875712340787443269631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.lo))) = N3.frac (-782302990917) 1099511627776 := root129_rdn_cert (-782302990917 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-782302990908 : Int)-1) * 10998391425783021450907447459840000 < (-7825360178293176502940522108458533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9338500213992145993049425567547391 rfl
  have hInt84 : (-7825360178293176502940522108458533 : Int) * 1099511627776 ≤ (-782302990908 : Int) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1659891211790875457858021892292608 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.hi))) = N3.frac (-782302990908) 1099511627776 := root129_rup_cert (-782302990908 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082E2.g.lo = N3.frac (-782302990917) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-782302990917 : Int) * 1099511627776 = (-782302990917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.lo))) = q11EdgeS000G022082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082E2.g.hi = N3.frac (-195575747727) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-782302990908 : Int) * 274877906944 = (-195575747727 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E2AtanValue.hi))) = q11EdgeS000G022082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082E2.l.lo = N3.frac (-986889671451) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-986889671451 : Int) * 1099511627776 = (-986889671451 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.lo) = q11EdgeS000G022082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082E2.l.hi = N3.frac (-1973779342861) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1973779342861 : Int) * 2199023255552 = (-1973779342861 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E2LogValue.hi) = q11EdgeS000G022082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082E2.a.lo = N3.frac (1620347424179) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1620347424179 : Int) * 1099511627776 = (1620347424179 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082E2AtanValue.lo = q11EdgeS000G022082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082E2.a.hi = N3.frac (1620347424181) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1620347424181 : Int) * 1099511627776 = (1620347424181 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082E2AtanValue.hi = q11EdgeS000G022082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082E2_exact : edge (q11EdgeS000G022082X - 2) q11EdgeS000G022082Y = q11EdgeS000G022082E2 := by
  rw [q11EdgeS000G022082E2U_exact]
  exact q11EdgeS000G022082E2AtU_exact

end Li2Lean.P0.Q11Data
end
