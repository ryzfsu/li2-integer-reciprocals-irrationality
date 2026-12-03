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
def q11EdgeS000G022082F03U : Rat := ((29536989074499243204741 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082F03LogArgument : Rat := ((872472775479113275038579067777148064044877081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082F03AtanArgument : Rat := ((9845663024833081068247 : Rat) / 65871838550000000000)
theorem q11EdgeS000G022082F03U_exact : q11EdgeS000G022082X + frequencyEdge 3 = q11EdgeS000G022082F03U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 2 + (7 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (29536989074499243204741 : Int) * 5001489364887230045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G022082X + frequencyEdge 3) = N3.frac (29536989074499243204741) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082F03U = N3.frac (29536989074499243204741) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29536989074499243204741 : Int) * 5001489364887230045000 = (29536989074499243204741 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X + frequencyEdge 3) = q11EdgeS000G022082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082F03LogArgument_exact : q11EdgeS000G022082F03U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082F03LogArgument := by
  have hBridge1 : q11EdgeS000G022082F03U = N3.frac (29536989074499243204741) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29536989074499243204741 : Int) * (29536989074499243204741 : Int) * (25014895867080067763764659912750702025000000 : Int) = (872433723587087659643656567777148064044877081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082F03U * q11EdgeS000G022082F03U) = N3.frac (872433723587087659643656567777148064044877081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03U ^ 2) = (q11EdgeS000G022082F03U * q11EdgeS000G022082F03U) := pow_two q11EdgeS000G022082F03U
  have hBridge8 : (q11EdgeS000G022082F03U ^ 2) = N3.frac (872433723587087659643656567777148064044877081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872433723587087659643656567777148064044877081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (872472775479113275038579067777148064044877081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082F03U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (872472775479113275038579067777148064044877081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082F03LogArgument = N3.frac (872472775479113275038579067777148064044877081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872472775479113275038579067777148064044877081 : Int) * 25014895867080067763764659912750702025000000 = (872472775479113275038579067777148064044877081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082F03U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082F03AtanArgument_exact : q11EdgeS000G022082F03U / q11EdgeS000G022082Y = q11EdgeS000G022082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G022082F03U = N3.frac (29536989074499243204741) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29536989074499243204741 : Int) * 1000297872977446009 * (65871838550000000000 : Int) = (9845663024833081068247 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082F03U / q11EdgeS000G022082Y) = N3.frac (9845663024833081068247) (65871838550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082F03AtanArgument = N3.frac (9845663024833081068247) (65871838550000000000) := rfl
  have hInt10 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9845663024833081068247 : Int) * 65871838550000000000 = (9845663024833081068247 : Int) * 65871838550000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082F03U / q11EdgeS000G022082Y) = q11EdgeS000G022082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082F03LogK : Int := 5
def q11EdgeS000G022082F03LogDown : Rat := ((1198403401635 : Rat) / 1099511627776)
def q11EdgeS000G022082F03LogUp : Rat := ((299600850409 : Rat) / 274877906944)
def q11EdgeS000G022082F03LogY : Rat := ((98891773859 : Rat) / 2297915029411)
theorem q11EdgeS000G022082F03LogK_exact : logRed q11EdgeS000G022082F03LogArgument = q11EdgeS000G022082F03LogK := by
  have hBridge1 : q11EdgeS000G022082F03LogArgument = N3.frac (872472775479113275038579067777148064044877081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7600953244710327841336377556300766250302679 : Int) * 872472775479113275038579067777148064044877081 + (265107030984154401407150925607696751611509904 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082F03LogArgument.num = (872472775479113275038579067777148064044877081 : Int) ∧ q11EdgeS000G022082F03LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (-7600953244710327841336377556300766250302679) (265107030984154401407150925607696751611509904) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872472775479113275038579067777148064044877081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872472775479113275038579067777148064044877081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872472775479113275038579067777148064044877081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800476667746562168440469117208022464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872472775479113275038579067777148064044877081 : Int) * 1 * (800476667746562168440469117208022464800000000 : Int) = (872472775479113275038579067777148064044877081 : Int) * 25014895867080067763764659912750702025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082F03LogArgument / pow2z (5 : Int)) = N3.frac (872472775479113275038579067777148064044877081) (800476667746562168440469117208022464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800476667746562168440469117208022464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800476667746562168440469117208022464799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872472775479113275038579067777148064044877081 : Int) * 3 ≤ (4 : Int) * 800476667746562168440469117208022464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584488344548908848646139265500645667065368757 rfl
  have hBridge42 : (q11EdgeS000G022082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800476667746562168440469117208022464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800476667746562168440469117208022464799999999 rfl
  have hInt45 : (2 : Int) * 800476667746562168440469117208022464800000000 ≤ (872472775479113275038579067777148064044877081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016464990944215488234798968915399262534631243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G022082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872472775479113275038579067777148064044877081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G022082F03LogDown_exact : rdn (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK) = q11EdgeS000G022082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogArgument = N3.frac (872472775479113275038579067777148064044877081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800476667746562168440469117208022464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872472775479113275038579067777148064044877081 : Int) * 1 * (800476667746562168440469117208022464800000000 : Int) = (872472775479113275038579067777148064044877081 : Int) * 25014895867080067763764659912750702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK) = N3.frac (872472775479113275038579067777148064044877081) (800476667746562168440469117208022464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800476667746562168440469117208022464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198403401635 : Int) * 800476667746562168440469117208022464800000000 ≤ (872472775479113275038579067777148064044877081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354622590698426952473062185132848096145401856 rfl
  have hInt18 : (872472775479113275038579067777148064044877081 : Int) * 1099511627776 < ((1198403401635 : Int)+1) * 800476667746562168440469117208022464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445854077048135215967406932075174368654598143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK)) = N3.frac (1198403401635) 1099511627776 := root129_rdn_cert (1198403401635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F03LogDown = N3.frac (1198403401635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198403401635 : Int) * 1099511627776 = (1198403401635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK)) = q11EdgeS000G022082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F03LogUp_exact : rup (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK) = q11EdgeS000G022082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogArgument = N3.frac (872472775479113275038579067777148064044877081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800476667746562168440469117208022464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872472775479113275038579067777148064044877081 : Int) * 1 * (800476667746562168440469117208022464800000000 : Int) = (872472775479113275038579067777148064044877081 : Int) * 25014895867080067763764659912750702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK) = N3.frac (872472775479113275038579067777148064044877081) (800476667746562168440469117208022464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800476667746562168440469117208022464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198403401636 : Int)-1) * 800476667746562168440469117208022464800000000 < (872472775479113275038579067777148064044877081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354622590698426952473062185132848096145401855 rfl
  have hInt18 : (872472775479113275038579067777148064044877081 : Int) * 1099511627776 ≤ (1198403401636 : Int) * 800476667746562168440469117208022464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445854077048135215967406932075174368654598144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK)) = N3.frac (1198403401636) 1099511627776 := root129_rup_cert (1198403401636 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F03LogUp = N3.frac (299600850409) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198403401636 : Int) * 274877906944 = (299600850409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082F03LogArgument / pow2z q11EdgeS000G022082F03LogK)) = q11EdgeS000G022082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F03LogY_exact : logCoordinate q11EdgeS000G022082F03LogDown = q11EdgeS000G022082F03LogY := by
  have hBridge1 : q11EdgeS000G022082F03LogDown = N3.frac (1198403401635) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198403401635 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98891773859 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082F03LogDown - (1 : Rat)) = N3.frac (98891773859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198403401635 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297915029411 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082F03LogDown + (1 : Rat)) = N3.frac (2297915029411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98891773859 : Int) * 1099511627776 * (2297915029411 : Int) = (98891773859 : Int) * 1099511627776 * (2297915029411 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082F03LogDown - (1 : Rat)) / (q11EdgeS000G022082F03LogDown + (1 : Rat))) = N3.frac (98891773859) (2297915029411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082F03LogDown = ((q11EdgeS000G022082F03LogDown - (1 : Rat)) / (q11EdgeS000G022082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082F03LogDown = N3.frac (98891773859) (2297915029411) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt23 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98891773859 : Int) * 2297915029411 = (98891773859 : Int) * 2297915029411 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082F03LogDown = q11EdgeS000G022082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082F03LogH0 : Rat := ((14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268 : Rat) / 14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465)
def q11EdgeS000G022082F03LogH1 : Rat := ((898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363 : Rat) / 2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665)
def q11EdgeS000G022082F03LogH2 : Rat := ((102167319951011698085794256168262283020888235364802127973395818373066031183968 : Rat) / 510160738594227084023472365951349838312114468832597855828477298820297397984865)
def q11EdgeS000G022082F03LogH3 : Rat := ((2764376211896597491688964352535289139814531119694879 : Rat) / 19322757215710859400832132465296500341657312664867013)
def q11EdgeS000G022082F03LogH4 : Rat := ((58172564552755343306843060 : Rat) / 522760934756902742505685179)
def q11EdgeS000G022082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F03LogP1 : Rat := ((9779582936979595751881 : Rat) / 5280413482392956995006921)
def q11EdgeS000G022082F03LogP2 : Rat := ((95640242421262455895506642842335301715038161 : Rat) / 27882766545037315152715919863342713335724837900241)
def q11EdgeS000G022082F03LogP3 : Rat := ((935321682871570412437887070839744286007366310725872492129402530841 : Rat) / 147232536390830327279501404314963878300754536459624200816299364738902567961)
def q11EdgeS000G022082F03LogP4 : Rat := ((9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921 : Rat) / 777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081)
def q11EdgeS000G022082F03LogP5 : Rat := ((89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401 : Rat) / 4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601)
def q11EdgeS000G022082F03LogP6 : Rat := ((874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281 : Rat) / 21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521)
theorem q11EdgeS000G022082F03LogH6_exact : hsum (q11EdgeS000G022082F03LogY ^ 2) 6 0 = q11EdgeS000G022082F03LogH6 := by
  have hBridge1 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt2 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge6 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge8 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082F03LogH5_exact : hsum (q11EdgeS000G022082F03LogY ^ 2) 5 1 = q11EdgeS000G022082F03LogH5 := by
  have hBridge1 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt2 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge6 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge8 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9779582936979595751881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5280413482392956995006921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH6)) = q11EdgeS000G022082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 5 0 q11EdgeS000G022082F03LogH6 q11EdgeS000G022082F03LogH5 q11EdgeS000G022082F03LogH6_exact hBridge32
theorem q11EdgeS000G022082F03LogH4_exact : hsum (q11EdgeS000G022082F03LogY ^ 2) 4 2 = q11EdgeS000G022082F03LogH4 := by
  have hBridge1 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt2 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge6 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge8 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogH4 = N3.frac (58172564552755343306843060) (522760934756902742505685179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58084548306322526945076131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9779582936979595751881 : Int) * (1 : Int) * (58084548306322526945076131 : Int) = (9779582936979595751881 : Int) * 5280413482392956995006921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH5) = N3.frac (9779582936979595751881) (58084548306322526945076131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58084548306322526945076131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522760934756902742505685179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58084548306322526945076131 + (9779582936979595751881 : Int) * 9) * (522760934756902742505685179 : Int) = (58172564552755343306843060 : Int) * 9 * 58084548306322526945076131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH5)) = N3.frac (58172564552755343306843060) (522760934756902742505685179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522760934756902742505685179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522760934756902742505685179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58172564552755343306843060 : Int) * 522760934756902742505685179 = (58172564552755343306843060 : Int) * 522760934756902742505685179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH5)) = q11EdgeS000G022082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 4 1 q11EdgeS000G022082F03LogH5 q11EdgeS000G022082F03LogH4 q11EdgeS000G022082F03LogH5_exact hBridge32
theorem q11EdgeS000G022082F03LogH3_exact : hsum (q11EdgeS000G022082F03LogY ^ 2) 3 3 = q11EdgeS000G022082F03LogH3 := by
  have hBridge1 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt2 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge6 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge8 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogH3 = N3.frac (2764376211896597491688964352535289139814531119694879) (19322757215710859400832132465296500341657312664867013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F03LogH4 = N3.frac (58172564552755343306843060) (522760934756902742505685179) := rfl
  have hInt19 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522760934756902742505685179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2760393887958694200118876066470928620236758952123859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9779582936979595751881 : Int) * (58172564552755343306843060 : Int) * (2760393887958694200118876066470928620236758952123859 : Int) = (568903419700470224298326580622931368253166795860 : Int) * 5280413482392956995006921 * 522760934756902742505685179 := rfl
  have hBridge23 : ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH4) = N3.frac (568903419700470224298326580622931368253166795860) (2760393887958694200118876066470928620236758952123859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2760393887958694200118876066470928620236758952123859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19322757215710859400832132465296500341657312664867013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2760393887958694200118876066470928620236758952123859 + (568903419700470224298326580622931368253166795860 : Int) * 7) * (19322757215710859400832132465296500341657312664867013 : Int) = (2764376211896597491688964352535289139814531119694879 : Int) * 7 * 2760393887958694200118876066470928620236758952123859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH4)) = N3.frac (2764376211896597491688964352535289139814531119694879) (19322757215710859400832132465296500341657312664867013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19322757215710859400832132465296500341657312664867013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19322757215710859400832132465296500341657312664867013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2764376211896597491688964352535289139814531119694879 : Int) * 19322757215710859400832132465296500341657312664867013 = (2764376211896597491688964352535289139814531119694879 : Int) * 19322757215710859400832132465296500341657312664867013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH4)) = q11EdgeS000G022082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 3 2 q11EdgeS000G022082F03LogH4 q11EdgeS000G022082F03LogH3 q11EdgeS000G022082F03LogH4_exact hBridge32
theorem q11EdgeS000G022082F03LogH2_exact : hsum (q11EdgeS000G022082F03LogY ^ 2) 2 4 = q11EdgeS000G022082F03LogH2 := by
  have hBridge1 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt2 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge6 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge8 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogH2 = N3.frac (102167319951011698085794256168262283020888235364802127973395818373066031183968) (510160738594227084023472365951349838312114468832597855828477298820297397984865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F03LogH3 = N3.frac (2764376211896597491688964352535289139814531119694879) (19322757215710859400832132465296500341657312664867013) := rfl
  have hInt19 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19322757215710859400832132465296500341657312664867013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102032147718845416804694473190269967662422893766519571165695459764059479596973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9779582936979595751881 : Int) * (2764376211896597491688964352535289139814531119694879 : Int) * (102032147718845416804694473190269967662422893766519571165695459764059479596973 : Int) = (27034446433256256219956595598463071693068319656511361540071721801310317399 : Int) * 5280413482392956995006921 * 19322757215710859400832132465296500341657312664867013 := rfl
  have hBridge23 : ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH3) = N3.frac (27034446433256256219956595598463071693068319656511361540071721801310317399) (102032147718845416804694473190269967662422893766519571165695459764059479596973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102032147718845416804694473190269967662422893766519571165695459764059479596973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510160738594227084023472365951349838312114468832597855828477298820297397984865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102032147718845416804694473190269967662422893766519571165695459764059479596973 + (27034446433256256219956595598463071693068319656511361540071721801310317399 : Int) * 5) * (510160738594227084023472365951349838312114468832597855828477298820297397984865 : Int) = (102167319951011698085794256168262283020888235364802127973395818373066031183968 : Int) * 5 * 102032147718845416804694473190269967662422893766519571165695459764059479596973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH3)) = N3.frac (102167319951011698085794256168262283020888235364802127973395818373066031183968) (510160738594227084023472365951349838312114468832597855828477298820297397984865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510160738594227084023472365951349838312114468832597855828477298820297397984865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510160738594227084023472365951349838312114468832597855828477298820297397984865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102167319951011698085794256168262283020888235364802127973395818373066031183968 : Int) * 510160738594227084023472365951349838312114468832597855828477298820297397984865 = (102167319951011698085794256168262283020888235364802127973395818373066031183968 : Int) * 510160738594227084023472365951349838312114468832597855828477298820297397984865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH3)) = q11EdgeS000G022082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 2 3 q11EdgeS000G022082F03LogH3 q11EdgeS000G022082F03LogH2 q11EdgeS000G022082F03LogH3_exact hBridge32
theorem q11EdgeS000G022082F03LogH1_exact : hsum (q11EdgeS000G022082F03LogY ^ 2) 1 5 = q11EdgeS000G022082F03LogH1 := by
  have hBridge1 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt2 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge6 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge8 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogH1 = N3.frac (898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363) (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F03LogH2 = N3.frac (102167319951011698085794256168262283020888235364802127973395818373066031183968) (510160738594227084023472365951349838312114468832597855828477298820297397984865) := rfl
  have hInt19 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510160738594227084023472365951349838312114468832597855828477298820297397984865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9779582936979595751881 : Int) * (102167319951011698085794256168262283020888235364802127973395818373066031183968 : Int) * (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) = (999153778909849031141295368102930760619701131321831256695760642209879300031962262546967725593043808 : Int) * 5280413482392956995006921 * 510160738594227084023472365951349838312114468832597855828477298820297397984865 := rfl
  have hBridge23 : ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH2) = N3.frac (999153778909849031141295368102930760619701131321831256695760642209879300031962262546967725593043808) (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 + (999153778909849031141295368102930760619701131321831256695760642209879300031962262546967725593043808 : Int) * 3) * (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) = (898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363 : Int) * 3 * 2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH2)) = N3.frac (898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363) (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363 : Int) * 2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 = (898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363 : Int) * 2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH2)) = q11EdgeS000G022082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 1 4 q11EdgeS000G022082F03LogH2 q11EdgeS000G022082F03LogH1 q11EdgeS000G022082F03LogH2_exact hBridge32
theorem q11EdgeS000G022082F03LogH0_exact : hsum (q11EdgeS000G022082F03LogY ^ 2) 0 6 = q11EdgeS000G022082F03LogH0 := by
  have hBridge1 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt2 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge6 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge8 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F03LogH0 = N3.frac (14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268) (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F03LogH1 = N3.frac (898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363) (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665) := rfl
  have hInt19 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9779582936979595751881 : Int) * (898952367865745066583004331161847030213992556482165892923502681952287599333075555547052595782969127363 : Int) * (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) = (8791379237937245112785982826408136806203407093667188717449974640016599319545321863263312333801927205213475889981768435819803 : Int) * 5280413482392956995006921 * 2693859642260505652655589107381232298360118566052532185000420763930233160099130779853516884172128250665 := rfl
  have hBridge23 : ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH1) = N3.frac (8791379237937245112785982826408136806203407093667188717449974640016599319545321863263312333801927205213475889981768435819803) (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 + (8791379237937245112785982826408136806203407093667188717449974640016599319545321863263312333801927205213475889981768435819803 : Int) * 1) * (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) = (14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268 : Int) * 1 * 14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH1)) = N3.frac (14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268) (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268 : Int) * 14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 = (14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268 : Int) * 14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F03LogY ^ 2) * q11EdgeS000G022082F03LogH1)) = q11EdgeS000G022082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 0 5 q11EdgeS000G022082F03LogH1 q11EdgeS000G022082F03LogH0 q11EdgeS000G022082F03LogH1_exact hBridge32
theorem q11EdgeS000G022082F03LogP0_exact : (q11EdgeS000G022082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F03LogP0 := by
  have hBridge1 : q11EdgeS000G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082F03LogP1_exact : (q11EdgeS000G022082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F03LogP1 := by
  have hBridge1 : q11EdgeS000G022082F03LogP1 = N3.frac (9779582936979595751881) (5280413482392956995006921) := rfl
  have hBridge2 : q11EdgeS000G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt4 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge8 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge10 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9779582936979595751881 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 1 * 5280413482392956995006921 := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogP0 * (q11EdgeS000G022082F03LogY ^ 2)) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9779582936979595751881 : Int) * 5280413482392956995006921 = (9779582936979595751881 : Int) * 5280413482392956995006921 := rfl
  have hBridge19 : (q11EdgeS000G022082F03LogP0 * (q11EdgeS000G022082F03LogY ^ 2)) = q11EdgeS000G022082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 0 q11EdgeS000G022082F03LogP0 q11EdgeS000G022082F03LogP1 q11EdgeS000G022082F03LogP0_exact hBridge19
theorem q11EdgeS000G022082F03LogP2_exact : (q11EdgeS000G022082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F03LogP2 := by
  have hBridge1 : q11EdgeS000G022082F03LogP2 = N3.frac (95640242421262455895506642842335301715038161) (27882766545037315152715919863342713335724837900241) := rfl
  have hBridge2 : q11EdgeS000G022082F03LogP1 = N3.frac (9779582936979595751881) (5280413482392956995006921) := rfl
  have hBridge3 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt4 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge8 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge10 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge9.trans hBridge8
  have hInt11 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27882766545037315152715919863342713335724837900241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9779582936979595751881 : Int) * (9779582936979595751881 : Int) * (27882766545037315152715919863342713335724837900241 : Int) = (95640242421262455895506642842335301715038161 : Int) * 5280413482392956995006921 * 5280413482392956995006921 := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogP1 * (q11EdgeS000G022082F03LogY ^ 2)) = N3.frac (95640242421262455895506642842335301715038161) (27882766545037315152715919863342713335724837900241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27882766545037315152715919863342713335724837900241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27882766545037315152715919863342713335724837900241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95640242421262455895506642842335301715038161 : Int) * 27882766545037315152715919863342713335724837900241 = (95640242421262455895506642842335301715038161 : Int) * 27882766545037315152715919863342713335724837900241 := rfl
  have hBridge19 : (q11EdgeS000G022082F03LogP1 * (q11EdgeS000G022082F03LogY ^ 2)) = q11EdgeS000G022082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 1 q11EdgeS000G022082F03LogP1 q11EdgeS000G022082F03LogP2 q11EdgeS000G022082F03LogP1_exact hBridge19
theorem q11EdgeS000G022082F03LogP3_exact : (q11EdgeS000G022082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F03LogP3 := by
  have hBridge1 : q11EdgeS000G022082F03LogP3 = N3.frac (935321682871570412437887070839744286007366310725872492129402530841) (147232536390830327279501404314963878300754536459624200816299364738902567961) := rfl
  have hBridge2 : q11EdgeS000G022082F03LogP2 = N3.frac (95640242421262455895506642842335301715038161) (27882766545037315152715919863342713335724837900241) := rfl
  have hBridge3 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt4 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge8 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge10 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge9.trans hBridge8
  have hInt11 : (27882766545037315152715919863342713335724837900241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147232536390830327279501404314963878300754536459624200816299364738902567961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95640242421262455895506642842335301715038161 : Int) * (9779582936979595751881 : Int) * (147232536390830327279501404314963878300754536459624200816299364738902567961 : Int) = (935321682871570412437887070839744286007366310725872492129402530841 : Int) * 27882766545037315152715919863342713335724837900241 * 5280413482392956995006921 := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogP2 * (q11EdgeS000G022082F03LogY ^ 2)) = N3.frac (935321682871570412437887070839744286007366310725872492129402530841) (147232536390830327279501404314963878300754536459624200816299364738902567961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147232536390830327279501404314963878300754536459624200816299364738902567961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147232536390830327279501404314963878300754536459624200816299364738902567961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (935321682871570412437887070839744286007366310725872492129402530841 : Int) * 147232536390830327279501404314963878300754536459624200816299364738902567961 = (935321682871570412437887070839744286007366310725872492129402530841 : Int) * 147232536390830327279501404314963878300754536459624200816299364738902567961 := rfl
  have hBridge19 : (q11EdgeS000G022082F03LogP2 * (q11EdgeS000G022082F03LogY ^ 2)) = q11EdgeS000G022082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 2 q11EdgeS000G022082F03LogP2 q11EdgeS000G022082F03LogP3 q11EdgeS000G022082F03LogP2_exact hBridge19
theorem q11EdgeS000G022082F03LogP4_exact : (q11EdgeS000G022082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F03LogP4 := by
  have hBridge1 : q11EdgeS000G022082F03LogP4 = N3.frac (9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921) (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081) := rfl
  have hBridge2 : q11EdgeS000G022082F03LogP3 = N3.frac (935321682871570412437887070839744286007366310725872492129402530841) (147232536390830327279501404314963878300754536459624200816299364738902567961) := rfl
  have hBridge3 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt4 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge8 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge10 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge9.trans hBridge8
  have hInt11 : (147232536390830327279501404314963878300754536459624200816299364738902567961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (935321682871570412437887070839744286007366310725872492129402530841 : Int) * (9779582936979595751881 : Int) * (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 : Int) = (9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921 : Int) * 147232536390830327279501404314963878300754536459624200816299364738902567961 * 5280413482392956995006921 := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogP3 * (q11EdgeS000G022082F03LogY ^ 2)) = N3.frac (9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921) (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921 : Int) * 777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 = (9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921 : Int) * 777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 := rfl
  have hBridge19 : (q11EdgeS000G022082F03LogP3 * (q11EdgeS000G022082F03LogY ^ 2)) = q11EdgeS000G022082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 3 q11EdgeS000G022082F03LogP3 q11EdgeS000G022082F03LogP4 q11EdgeS000G022082F03LogP3_exact hBridge19
theorem q11EdgeS000G022082F03LogP5_exact : (q11EdgeS000G022082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F03LogP5 := by
  have hBridge1 : q11EdgeS000G022082F03LogP5 = N3.frac (89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401) (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601) := rfl
  have hBridge2 : q11EdgeS000G022082F03LogP4 = N3.frac (9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921) (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081) := rfl
  have hBridge3 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt4 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge8 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge10 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge9.trans hBridge8
  have hInt11 : (777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9147055970397850632183220815210711669411371156585175906400599433295094656122493686261921 : Int) * (9779582936979595751881 : Int) * (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 : Int) = (89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401 : Int) * 777448670205052136408539424929648570955301173463934252525373957844223134227743370809095781867858081 * 5280413482392956995006921 := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogP4 * (q11EdgeS000G022082F03LogY ^ 2)) = N3.frac (89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401) (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401 : Int) * 4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 = (89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401 : Int) * 4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 := rfl
  have hBridge19 : (q11EdgeS000G022082F03LogP4 * (q11EdgeS000G022082F03LogY ^ 2)) = q11EdgeS000G022082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 4 q11EdgeS000G022082F03LogP4 q11EdgeS000G022082F03LogP5 q11EdgeS000G022082F03LogP4_exact hBridge19
theorem q11EdgeS000G022082F03LogP6_exact : (q11EdgeS000G022082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F03LogP6 := by
  have hBridge1 : q11EdgeS000G022082F03LogP6 = N3.frac (874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281) (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521) := rfl
  have hBridge2 : q11EdgeS000G022082F03LogP5 = N3.frac (89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401) (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601) := rfl
  have hBridge3 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hInt4 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge8 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge10 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge9.trans hBridge8
  have hInt11 : (4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89454392491700158344395311278694538457620105386545103161619847374473118833768137934948199580810477822294423401 : Int) * (9779582936979595751881 : Int) * (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 : Int) = (874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281 : Int) * 4105250440019232898820458682914962126189872225937956594000520178263821494479922467754330163740672162354386792502534040778601 * 5280413482392956995006921 := rfl
  have hBridge15 : (q11EdgeS000G022082F03LogP5 * (q11EdgeS000G022082F03LogY ^ 2)) = N3.frac (874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281) (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281 : Int) * 21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 = (874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281 : Int) * 21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 := rfl
  have hBridge19 : (q11EdgeS000G022082F03LogP5 * (q11EdgeS000G022082F03LogY ^ 2)) = q11EdgeS000G022082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03LogY ^ 2) 5 q11EdgeS000G022082F03LogP5 q11EdgeS000G022082F03LogP6 q11EdgeS000G022082F03LogP5_exact hBridge19
def q11EdgeS000G022082F03LogPositive : QI := ⟨((1952655667847 : Rat) / 549755813888), ((244081958481 : Rat) / 68719476736)⟩
theorem q11EdgeS000G022082F03LogPositive_exact : logPos q11EdgeS000G022082F03LogArgument q11EdgeS000G022082F03LogK = q11EdgeS000G022082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082F03LogArgument q11EdgeS000G022082F03LogK q11EdgeS000G022082F03LogDown q11EdgeS000G022082F03LogUp q11EdgeS000G022082F03LogY q11EdgeS000G022082F03LogH0 q11EdgeS000G022082F03LogP6 q11EdgeS000G022082F03LogPositive
    q11EdgeS000G022082F03LogDown_exact q11EdgeS000G022082F03LogUp_exact q11EdgeS000G022082F03LogY_exact q11EdgeS000G022082F03LogH0_exact q11EdgeS000G022082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F03LogDown = N3.frac (1198403401635) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082F03LogUp = N3.frac (299600850409) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G022082F03LogY = N3.frac (98891773859) (2297915029411) := rfl
  have hBridge7 : q11EdgeS000G022082F03LogH0 = N3.frac (14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268) (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465) := rfl
  have hBridge8 : q11EdgeS000G022082F03LogP6 = N3.frac (874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281) (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198403401635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198403401634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297915029411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297915029410 rfl
  have hInt15 : (0 : Int) * 2297915029411 ≤ (98891773859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98891773859 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G022082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98891773859 : Int) * (14233484153904579239525675319126751904054110669968686786929252392324158077692476672632017329695230969763163711911262219733672268 : Int) * (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 : Int) = (1407574496173591602019719278083340406652916777673902356344208944613655388041732555655558232091189826452592052586723568109152685134675642212 : Int) * 2297915029411 * 14224692774666641994412889336300343767247907262875019598211802417684141478372931350768754017361429042557950236021280451297852465 := rfl
  have hBridge21 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0) = N3.frac (1407574496173591602019719278083340406652916777673902356344208944613655388041732555655558232091189826452592052586723568109152685134675642212) (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1407574496173591602019719278083340406652916777673902356344208944613655388041732555655558232091189826452592052586723568109152685134675642212 : Int) * (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 : Int) = (2815148992347183204039438556166680813305833555347804712688417889227310776083465111311116464182379652905184105173447136218305370269351284424 : Int) * 1 * 32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) = N3.frac (2815148992347183204039438556166680813305833555347804712688417889227310776083465111311116464182379652905184105173447136218305370269351284424) (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49812868693107318217567461860516388689511016294547515711597002257790137101922099443158811458244146220493354950166846366634102493828352972173960474300507882790131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98891773859 : Int) * (874826650449706533045311495084914129750881157745298812063732217974847419588108560939301851597223402196068272502072066532055956167281 : Int) * (49812868693107318217567461860516388689511016294547515711597002257790137101922099443158811458244146220493354950166846366634102493828352972173960474300507882790131 : Int) = (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379 : Int) * 2297915029411 * 21677419772077176614890289867109128670105044345890973536705047649611922407567664388885678589820534360618917092235298419176401515039158547360223697521 := rfl
  have hBridge31 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) = N3.frac (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379) (49812868693107318217567461860516388689511016294547515711597002257790137101922099443158811458244146220493354950166846366634102493828352972173960474300507882790131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297915029411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98891773859 : Int) * (98891773859 : Int) * (5280413482392956995006921 : Int) = (9779582936979595751881 : Int) * 2297915029411 * 2297915029411 := rfl
  have hBridge36 : (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) = N3.frac (9779582936979595751881) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G022082F03LogY ^ 2) = (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogY) := pow_two q11EdgeS000G022082F03LogY
  have hBridge38 : (q11EdgeS000G022082F03LogY ^ 2) = N3.frac (9779582936979595751881) (5280413482392956995006921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5280413482392956995006921 - (9779582936979595751881 : Int) * 1) * (5280413482392956995006921 : Int) = (5270633899455977399255040 : Int) * 1 * 5280413482392956995006921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2)) = N3.frac (5270633899455977399255040) (5280413482392956995006921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49812868693107318217567461860516388689511016294547515711597002257790137101922099443158811458244146220493354950166846366634102493828352972173960474300507882790131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5280413482392956995006921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49720612834292952581576052430825405998840041714478176507744850700740323738977519912006181470806315658745238100514007997476454680259668675677403604571408239165440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5270633899455977399255040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379 : Int) * 5280413482392956995006921 * (49720612834292952581576052430825405998840041714478176507744850700740323738977519912006181470806315658745238100514007997476454680259668675677403604571408239165440 : Int) = (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379 : Int) * 49812868693107318217567461860516388689511016294547515711597002257790137101922099443158811458244146220493354950166846366634102493828352972173960474300507882790131 * (5270633899455977399255040 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))) = N3.frac (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379) (49720612834292952581576052430825405998840041714478176507744850700740323738977519912006181470806315658745238100514007997476454680259668675677403604571408239165440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49720612834292952581576052430825405998840041714478176507744850700740323738977519912006181470806315658745238100514007997476454680259668675677403604571408239165440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379 : Int) * (24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 : Int) = (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379 : Int) * 1 * 49720612834292952581576052430825405998840041714478176507744850700740323738977519912006181470806315658745238100514007997476454680259668675677403604571408239165440 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2)))) = N3.frac (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379) (24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G022082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G022082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G022082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G022082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((299600850409 : Int) * 1099511627776 - (1198403401635 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G022082F03LogUp - q11EdgeS000G022082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198403401635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198403401635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198403401635 : Int) = (1 : Int) * 1099511627776 * (1198403401635 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G022082F03LogUp - q11EdgeS000G022082F03LogDown) / q11EdgeS000G022082F03LogDown) = N3.frac (1) (1198403401635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2815148992347183204039438556166680813305833555347804712688417889227310776083465111311116464182379652905184105173447136218305370269351284424 : Int) * 24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 - (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379 : Int) * 32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115) * (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 : Int) = (14987494657661009180690323094421739379835634920549384364510157083598869640006087089039654123786907068605800278027044069124000020729023953510155633243525988169051 : Int) * 32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 * 24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) = N3.frac (14987494657661009180690323094421739379835634920549384364510157083598869640006087089039654123786907068605800278027044069124000020729023953510155633243525988169051) (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G022082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14987494657661009180690323094421739379835634920549384364510157083598869640006087089039654123786907068605800278027044069124000020729023953510155633243525988169051 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040) * (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 : Int) = (11789365581306645530134937996648402391355671402054123495927900828641687369218791572444725778830879797029357482142773995230719406063962385708627528689745053604609992087879565743 : Int) * 174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) + ((q11EdgeS000G022082F03LogK : Rat) * L2.lo)) = N3.frac (11789365581306645530134937996648402391355671402054123495927900828641687369218791572444725778830879797029357482142773995230719406063962385708627528689745053604609992087879565743) (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19335793880002814892835131500876546777326682888963735308567441939176792565157924410224626127535789422845370372422114221240843486767648929430101401777769870786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2815148992347183204039438556166680813305833555347804712688417889227310776083465111311116464182379652905184105173447136218305370269351284424 : Int) * 24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 + (86513159282098819118831854972150518121757923457732196442987947595501105967936918733951359333492594642276187583199698912408879991628769026907379 : Int) * 32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115) * (19335793880002814892835131500876546777326682888963735308567441939176792565157924410224626127535789422845370372422114221240843486767648929430101401777769870786560 : Int) = (1665277184184556710208283671533911893720178281184070896569009499094402204648594825117237519433752149324981216324818784554514020613867636359386168449588040541373 : Int) * 32687135315660535834311902296902092717844885356497651168442075355639974871783619565328065345264912622946541787278715059865984000231613848115 * 24860306417146476290788026215412702999420020857239088253872425350370161869488759956003090735403157829372619050257003998738227340129834337838701802285704119582720 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) = N3.frac (1665277184184556710208283671533911893720178281184070896569009499094402204648594825117237519433752149324981216324818784554514020613867636359386168449588040541373) (19335793880002814892835131500876546777326682888963735308567441939176792565157924410224626127535789422845370372422114221240843486767648929430101401777769870786560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19335793880002814892835131500876546777326682888963735308567441939176792565157924410224626127535789422845370372422114221240843486767648929430101401777769870786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198403401635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1665277184184556710208283671533911893720178281184070896569009499094402204648594825117237519433752149324981216324818784554514020613867636359386168449588040541373 : Int) * 1198403401635 + (1 : Int) * 19335793880002814892835131500876546777326682888963735308567441939176792565157924410224626127535789422845370372422114221240843486767648929430101401777769870786560) * (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 : Int) = (14987494657806222049887709776491383439147697028459864355104919182736627416125221558877321692846100587154039510689002846404609314110145831705209389594398978525861 : Int) * 19335793880002814892835131500876546777326682888963735308567441939176792565157924410224626127535789422845370372422114221240843486767648929430101401777769870786560 * 1198403401635 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) + ((q11EdgeS000G022082F03LogUp - q11EdgeS000G022082F03LogDown) / q11EdgeS000G022082F03LogDown)) = N3.frac (14987494657806222049887709776491383439147697028459864355104919182736627416125221558877321692846100587154039510689002846404609314110145831705209389594398978525861) (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G022082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14987494657806222049887709776491383439147697028459864355104919182736627416125221558877321692846100587154039510689002846404609314110145831705209389594398978525861 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040) * (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 : Int) = (11789365581309415245826838200480452156551320416058829394128402515293701641241127947816670649483866325750372409213412066315860606322982561988666204250799611255770510029926678097 : Int) * 174022144920025334035516183507888920995940146000673617777106977452591133086421319692021635147822104805608333351799027991167591380908840364870912615999928837079040 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) + ((q11EdgeS000G022082F03LogUp - q11EdgeS000G022082F03LogDown) / q11EdgeS000G022082F03LogDown)) + ((q11EdgeS000G022082F03LogK : Rat) * L2.hi)) = N3.frac (11789365581309415245826838200480452156551320416058829394128402515293701641241127947816670649483866325750372409213412066315860606322982561988666204250799611255770510029926678097) (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905311335694 : Int) * 3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 ≤ (11789365581306645530134937996648402391355671402054123495927900828641687369218791572444725778830879797029357482142773995230719406063962385708627528689745053604609992087879565743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1004619942918290815343008647698737743401824775639405197810192496085584159444252418417394826212930513219936880163426676571485390966101848813527518530583462978942170333936877568 rfl
  have hInt114 : (11789365581306645530134937996648402391355671402054123495927900828641687369218791572444725778830879797029357482142773995230719406063962385708627528689745053604609992087879565743 : Int) * 1099511627776 < ((3905311335694 : Int)+1) * 3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2314589059004799814912045511616160194295397857735259447901839391971955457835206956811899667420761366159494526845679539690713846493249507022785969781182757821057829666063122431 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) + ((q11EdgeS000G022082F03LogK : Rat) * L2.lo))) = N3.frac (3905311335694) 1099511627776 := root129_rdn_cert (3905311335694 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905311335696 : Int)-1) * 3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 < (11789365581309415245826838200480452156551320416058829394128402515293701641241127947816670649483866325750372409213412066315860606322982561988666204250799611255770510029926678097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730745549873123399011184737290478306788204796846499262687864508490768057987655217787090562422136476071698346934720243906953001998539075347460784389953500102416308360836022271 rfl
  have hInt118 : (11789365581309415245826838200480452156551320416058829394128402515293701641241127947816670649483866325750372409213412066315860606322982561988666204250799611255770510029926678097 : Int) * 1099511627776 ≤ (3905311335696 : Int) * 3319209001923090630255054159314897937697222633374664645712031888057539617279459375229294493633691879379431407009106216262199237459351355836313488311766220800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2588463452049967231243869422024419630909017836528165383024167379566771559291804157442203931211555403307733060074385972355246235460812280488852703921812720697583691639163977728 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) + ((q11EdgeS000G022082F03LogUp - q11EdgeS000G022082F03LogDown) / q11EdgeS000G022082F03LogDown)) + ((q11EdgeS000G022082F03LogK : Rat) * L2.hi))) = N3.frac (3905311335696) 1099511627776 := root129_rup_cert (3905311335696 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G022082F03LogPositive.lo = N3.frac (1952655667847) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G022082F03LogPositive.hi = N3.frac (244081958481) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905311335694 : Int) * 549755813888 = (1952655667847 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) + ((q11EdgeS000G022082F03LogK : Rat) * L2.lo))) = q11EdgeS000G022082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905311335696 : Int) * 68719476736 = (244081958481 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082F03LogY * q11EdgeS000G022082F03LogP6) / ((1 : Rat) - (q11EdgeS000G022082F03LogY ^ 2))))) + ((q11EdgeS000G022082F03LogUp - q11EdgeS000G022082F03LogDown) / q11EdgeS000G022082F03LogDown)) + ((q11EdgeS000G022082F03LogK : Rat) * L2.hi))) = q11EdgeS000G022082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G022082F03LogValue : QI := ⟨((1952655667847 : Rat) / 549755813888), ((244081958481 : Rat) / 68719476736)⟩
theorem q11EdgeS000G022082F03LogValue_exact : logI q11EdgeS000G022082F03LogArgument = q11EdgeS000G022082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082F03LogArgument q11EdgeS000G022082F03LogK q11EdgeS000G022082F03LogPositive q11EdgeS000G022082F03LogValue q11EdgeS000G022082F03LogK_exact q11EdgeS000G022082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F03LogArgument = N3.frac (872472775479113275038579067777148064044877081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (872472775479113275038579067777148064044877081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872472775479113275038579067777148064044877080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F03LogPositive.lo = N3.frac (1952655667847) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G022082F03LogPositive.hi = N3.frac (244081958481) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G022082F03LogValue.lo = N3.frac (1952655667847) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G022082F03LogValue.hi = N3.frac (244081958481) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952655667847 : Int) * 549755813888 = (1952655667847 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G022082F03LogPositive.lo = q11EdgeS000G022082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (244081958481 : Int) * 68719476736 = (244081958481 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G022082F03LogPositive.hi = q11EdgeS000G022082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082F03AtanMagnitude : Rat := ((9845663024833081068247 : Rat) / 65871838550000000000)
def q11EdgeS000G022082F03AtanReduced : Rat := ((65871838550000000000 : Rat) / 9845663024833081068247)
def q11EdgeS000G022082F03AtanRatio : Rat := ((65871838550000000000 : Rat) / 9845663024833081068247)
def q11EdgeS000G022082F03AtanDown : Rat := ((1839054725 : Rat) / 274877906944)
def q11EdgeS000G022082F03AtanUp : Rat := ((7356218901 : Rat) / 1099511627776)
def q11EdgeS000G022082F03AtanIndex : Nat := 0
theorem q11EdgeS000G022082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082F03AtanArgument = q11EdgeS000G022082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082F03AtanArgument = N3.frac (9845663024833081068247) (65871838550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt5 : (0 : Int) * 65871838550000000000 ≤ (9845663024833081068247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9845663024833081068247 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082F03AtanMagnitude = N3.frac (9845663024833081068247) (65871838550000000000) := rfl
  have hInt8 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9845663024833081068247 : Int) * 65871838550000000000 = (9845663024833081068247 : Int) * 65871838550000000000 := rfl
  have hBridge11 : q11EdgeS000G022082F03AtanArgument = q11EdgeS000G022082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082F03AtanMagnitude = q11EdgeS000G022082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G022082F03AtanMagnitude = N3.frac (9845663024833081068247) (65871838550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt5 : (1 : Int) * 65871838550000000000 < (9845663024833081068247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9779791186283081068246 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65871838550000000000 * (9845663024833081068247 : Int) = (65871838550000000000 : Int) * 1 * (9845663024833081068247 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082F03AtanMagnitude) = N3.frac (65871838550000000000) (9845663024833081068247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082F03AtanReduced = N3.frac (65871838550000000000) (9845663024833081068247) := rfl
  have hInt14 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65871838550000000000 : Int) * 9845663024833081068247 = (65871838550000000000 : Int) * 9845663024833081068247 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082F03AtanMagnitude) = q11EdgeS000G022082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082F03AtanIndex_exact : atIdx q11EdgeS000G022082F03AtanReduced = q11EdgeS000G022082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G022082F03AtanReduced = N3.frac (65871838550000000000) (9845663024833081068247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9845663024833081068247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9845663024833081068246 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65871838550000000000 : Int) * 8 < (1 : Int) * 9845663024833081068247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9318688316433081068246 rfl
  have hBridge13 : q11EdgeS000G022082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082F03AtanIndex]
theorem q11EdgeS000G022082F03AtanRatio_exact : (q11EdgeS000G022082F03AtanReduced - (q11EdgeS000G022082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082F03AtanReduced * ((q11EdgeS000G022082F03AtanIndex : Rat) / 4)) = q11EdgeS000G022082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G022082F03AtanReduced = N3.frac (65871838550000000000) (9845663024833081068247) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65871838550000000000 : Int) * 1 - (0 : Int) * 9845663024833081068247) * (9845663024833081068247 : Int) = (65871838550000000000 : Int) * 9845663024833081068247 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082F03AtanReduced - ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (65871838550000000000) (9845663024833081068247) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65871838550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9845663024833081068247 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082F03AtanReduced * ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082F03AtanReduced * ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65871838550000000000 : Int) * 1 * (9845663024833081068247 : Int) = (65871838550000000000 : Int) * 9845663024833081068247 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F03AtanReduced - ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F03AtanReduced * ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65871838550000000000) (9845663024833081068247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082F03AtanRatio = N3.frac (65871838550000000000) (9845663024833081068247) := rfl
  have hInt35 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9845663024833081068247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65871838550000000000 : Int) * 9845663024833081068247 = (65871838550000000000 : Int) * 9845663024833081068247 := rfl
  have hBridge38 : ((q11EdgeS000G022082F03AtanReduced - ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F03AtanReduced * ((q11EdgeS000G022082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082F03AtanDown_exact : rdn q11EdgeS000G022082F03AtanRatio = q11EdgeS000G022082F03AtanDown := by
  have hBridge1 : q11EdgeS000G022082F03AtanRatio = N3.frac (65871838550000000000) (9845663024833081068247) := rfl
  have hInt2 : 0 < (9845663024833081068247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7356218900 : Int) * 9845663024833081068247 ≤ (65871838550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2400087265329228731700 rfl
  have hInt4 : (65871838550000000000 : Int) * 1099511627776 < ((7356218900 : Int)+1) * 9845663024833081068247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7445575759503852336546 rfl
  have hBridge5 : (rdn q11EdgeS000G022082F03AtanRatio) = N3.frac (7356218900) 1099511627776 := root129_rdn_cert (7356218900 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7356218900 : Int) * 274877906944 = (1839054725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082F03AtanRatio) = q11EdgeS000G022082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082F03AtanUp_exact : rup q11EdgeS000G022082F03AtanRatio = q11EdgeS000G022082F03AtanUp := by
  have hBridge1 : q11EdgeS000G022082F03AtanRatio = N3.frac (65871838550000000000) (9845663024833081068247) := rfl
  have hInt2 : 0 < (9845663024833081068247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7356218901 : Int)-1) * 9845663024833081068247 < (65871838550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2400087265329228731699 rfl
  have hInt4 : (65871838550000000000 : Int) * 1099511627776 ≤ (7356218901 : Int) * 9845663024833081068247 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7445575759503852336547 rfl
  have hBridge5 : (rup q11EdgeS000G022082F03AtanRatio) = N3.frac (7356218901) 1099511627776 := root129_rup_cert (7356218901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F03AtanUp = N3.frac (7356218901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7356218901 : Int) * 1099511627776 = (7356218901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082F03AtanRatio) = q11EdgeS000G022082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082F03AtanH0 : Rat := ((1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G022082F03AtanH1 : Rat := ((7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G022082F03AtanH2 : Rat := ((298922331268183720270929559248467661859921392637606166313927545767185133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G022082F03AtanH3 : Rat := ((565170409995248526557824878268620422926007702479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G022082F03AtanH4 : Rat := ((831106061884523654179871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G022082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F03AtanP1 : Rat := ((3382122281544825625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G022082F03AtanP2 : Rat := ((11438751127321976732441336211656640625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G022082F03AtanP3 : Rat := ((38687255060761650099916069276343864956773227138916015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G022082F03AtanP4 : Rat := ((130845027352809793551265893121180216778985177310791310092283520660400390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G022082F03AtanP5 : Rat := ((442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G022082F03AtanP6 : Rat := ((1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G022082F03AtanH6_exact : hsum (-q11EdgeS000G022082F03AtanDown ^ 2) 6 0 = q11EdgeS000G022082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge8 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (-3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082F03AtanH5_exact : hsum (-q11EdgeS000G022082F03AtanDown ^ 2) 5 1 = q11EdgeS000G022082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge8 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (-3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3382122281544825625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH6)) = q11EdgeS000G022082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F03AtanDown ^ 2) 5 0 q11EdgeS000G022082F03AtanH6 q11EdgeS000G022082F03AtanH5 q11EdgeS000G022082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_232245240370c13f : q11EdgeS000G022082F03AtanH4 = N3.frac (831106061884523654179871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanH4_exact : hsum (-q11EdgeS000G022082F03AtanDown ^ 2) 4 2 = q11EdgeS000G022082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge8 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (-3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F03AtanH4 = N3.frac (831106061884523654179871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_232245240370c13f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3382122281544825625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-3382122281544825625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH5) = N3.frac (-3382122281544825625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-3382122281544825625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831106061884523654179871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH5)) = N3.frac (831106061884523654179871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831106061884523654179871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831106061884523654179871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH5)) = q11EdgeS000G022082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F03AtanDown ^ 2) 4 1 q11EdgeS000G022082F03AtanH5 q11EdgeS000G022082F03AtanH4 q11EdgeS000G022082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c4f51d99f69e1b8 : q11EdgeS000G022082F03AtanH3 = N3.frac (565170409995248526557824878268620422926007702479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanH3_exact : hsum (-q11EdgeS000G022082F03AtanDown ^ 2) 3 3 = q11EdgeS000G022082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge8 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (-3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F03AtanH3 = N3.frac (565170409995248526557824878268620422926007702479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0c4f51d99f69e1b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F03AtanH4 = N3.frac (831106061884523654179871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_232245240370c13f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3382122281544825625 : Int) * (831106061884523654179871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-2810902330226620179480804768521583079994375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH4) = N3.frac (-2810902330226620179480804768521583079994375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-2810902330226620179480804768521583079994375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565170409995248526557824878268620422926007702479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH4)) = N3.frac (565170409995248526557824878268620422926007702479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565170409995248526557824878268620422926007702479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565170409995248526557824878268620422926007702479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH4)) = q11EdgeS000G022082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F03AtanDown ^ 2) 3 2 q11EdgeS000G022082F03AtanH4 q11EdgeS000G022082F03AtanH3 q11EdgeS000G022082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_206c6a1d75e8f161 : q11EdgeS000G022082F03AtanH2 = N3.frac (298922331268183720270929559248467661859921392637606166313927545767185133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanH2_exact : hsum (-q11EdgeS000G022082F03AtanDown ^ 2) 2 4 = q11EdgeS000G022082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge8 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (-3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F03AtanH2 = N3.frac (298922331268183720270929559248467661859921392637606166313927545767185133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_206c6a1d75e8f161
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F03AtanH3 = N3.frac (565170409995248526557824878268620422926007702479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0c4f51d99f69e1b8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3382122281544825625 : Int) * (565170409995248526557824878268620422926007702479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-1911475436514754467660807281200609873452943904740271309856935224375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH3) = N3.frac (-1911475436514754467660807281200609873452943904740271309856935224375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-1911475436514754467660807281200609873452943904740271309856935224375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298922331268183720270929559248467661859921392637606166313927545767185133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH3)) = N3.frac (298922331268183720270929559248467661859921392637606166313927545767185133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298922331268183720270929559248467661859921392637606166313927545767185133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298922331268183720270929559248467661859921392637606166313927545767185133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH3)) = q11EdgeS000G022082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F03AtanDown ^ 2) 2 3 q11EdgeS000G022082F03AtanH3 q11EdgeS000G022082F03AtanH2 q11EdgeS000G022082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_55c07618340a5a83 : q11EdgeS000G022082F03AtanH1 = N3.frac (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanH1_exact : hsum (-q11EdgeS000G022082F03AtanDown ^ 2) 1 5 = q11EdgeS000G022082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge8 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (-3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F03AtanH1 = N3.frac (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_55c07618340a5a83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F03AtanH2 = N3.frac (298922331268183720270929559248467661859921392637606166313927545767185133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_206c6a1d75e8f161
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3382122281544825625 : Int) * (298922331268183720270929559248467661859921392637606166313927545767185133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-202198375406689538537885491385437292146586993422663501757596034244936719659714223515486625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH2) = N3.frac (-202198375406689538537885491385437292146586993422663501757596034244936719659714223515486625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-202198375406689538537885491385437292146586993422663501757596034244936719659714223515486625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH2)) = N3.frac (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH2)) = q11EdgeS000G022082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F03AtanDown ^ 2) 1 4 q11EdgeS000G022082F03AtanH2 q11EdgeS000G022082F03AtanH1 q11EdgeS000G022082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eaf05a96a676f05c : q11EdgeS000G022082F03AtanH0 = N3.frac (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanH0_exact : hsum (-q11EdgeS000G022082F03AtanDown ^ 2) 0 6 = q11EdgeS000G022082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge8 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (-3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F03AtanH0 = N3.frac (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eaf05a96a676f05c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F03AtanH1 = N3.frac (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_55c07618340a5a83
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3382122281544825625 : Int) * (7528682770156853885309637378869676245954080595995877718849417504779548347205632751830321215071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-25462925747630116686044582429203072130163765240837003099085895202382042631128352534152698780415046746902816994375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH1) = N3.frac (-25462925747630116686044582429203072130163765240837003099085895202382042631128352534152698780415046746902816994375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-25462925747630116686044582429203072130163765240837003099085895202382042631128352534152698780415046746902816994375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH1)) = N3.frac (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F03AtanDown ^ 2)) * q11EdgeS000G022082F03AtanH1)) = q11EdgeS000G022082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F03AtanDown ^ 2) 0 5 q11EdgeS000G022082F03AtanH1 q11EdgeS000G022082F03AtanH0 q11EdgeS000G022082F03AtanH1_exact hBridge33
theorem q11EdgeS000G022082F03AtanP0_exact : (q11EdgeS000G022082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_665030fd78c7bdcd : q11EdgeS000G022082F03AtanP1 = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanP1_exact : (q11EdgeS000G022082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G022082F03AtanP1 = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_665030fd78c7bdcd
  have hBridge2 : q11EdgeS000G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge10 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3382122281544825625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03AtanP0 * (q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3382122281544825625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (3382122281544825625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F03AtanP0 * (q11EdgeS000G022082F03AtanDown ^ 2)) = q11EdgeS000G022082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03AtanDown ^ 2) 0 q11EdgeS000G022082F03AtanP0 q11EdgeS000G022082F03AtanP1 q11EdgeS000G022082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d41e99c6ab027ac : q11EdgeS000G022082F03AtanP2 = N3.frac (11438751127321976732441336211656640625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanP2_exact : (q11EdgeS000G022082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G022082F03AtanP2 = N3.frac (11438751127321976732441336211656640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d41e99c6ab027ac
  have hBridge2 : q11EdgeS000G022082F03AtanP1 = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_665030fd78c7bdcd
  have hBridge3 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge10 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3382122281544825625 : Int) * (3382122281544825625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (11438751127321976732441336211656640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03AtanP1 * (q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (11438751127321976732441336211656640625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11438751127321976732441336211656640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (11438751127321976732441336211656640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F03AtanP1 * (q11EdgeS000G022082F03AtanDown ^ 2)) = q11EdgeS000G022082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03AtanDown ^ 2) 1 q11EdgeS000G022082F03AtanP1 q11EdgeS000G022082F03AtanP2 q11EdgeS000G022082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60ff5424302148d7 : q11EdgeS000G022082F03AtanP3 = N3.frac (38687255060761650099916069276343864956773227138916015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanP3_exact : (q11EdgeS000G022082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G022082F03AtanP3 = N3.frac (38687255060761650099916069276343864956773227138916015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_60ff5424302148d7
  have hBridge2 : q11EdgeS000G022082F03AtanP2 = N3.frac (11438751127321976732441336211656640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d41e99c6ab027ac
  have hBridge3 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge10 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11438751127321976732441336211656640625 : Int) * (3382122281544825625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (38687255060761650099916069276343864956773227138916015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03AtanP2 * (q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (38687255060761650099916069276343864956773227138916015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38687255060761650099916069276343864956773227138916015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (38687255060761650099916069276343864956773227138916015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F03AtanP2 * (q11EdgeS000G022082F03AtanDown ^ 2)) = q11EdgeS000G022082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03AtanDown ^ 2) 2 q11EdgeS000G022082F03AtanP2 q11EdgeS000G022082F03AtanP3 q11EdgeS000G022082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9863e267620fa38 : q11EdgeS000G022082F03AtanP4 = N3.frac (130845027352809793551265893121180216778985177310791310092283520660400390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanP4_exact : (q11EdgeS000G022082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G022082F03AtanP4 = N3.frac (130845027352809793551265893121180216778985177310791310092283520660400390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b9863e267620fa38
  have hBridge2 : q11EdgeS000G022082F03AtanP3 = N3.frac (38687255060761650099916069276343864956773227138916015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_60ff5424302148d7
  have hBridge3 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge10 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38687255060761650099916069276343864956773227138916015625 : Int) * (3382122281544825625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (130845027352809793551265893121180216778985177310791310092283520660400390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03AtanP3 * (q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (130845027352809793551265893121180216778985177310791310092283520660400390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130845027352809793551265893121180216778985177310791310092283520660400390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (130845027352809793551265893121180216778985177310791310092283520660400390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F03AtanP3 * (q11EdgeS000G022082F03AtanDown ^ 2)) = q11EdgeS000G022082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03AtanDown ^ 2) 3 q11EdgeS000G022082F03AtanP3 q11EdgeS000G022082F03AtanP4 q11EdgeS000G022082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aaef3c3071acb890 : q11EdgeS000G022082F03AtanP5 = N3.frac (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanP5_exact : (q11EdgeS000G022082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G022082F03AtanP5 = N3.frac (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aaef3c3071acb890
  have hBridge2 : q11EdgeS000G022082F03AtanP4 = N3.frac (130845027352809793551265893121180216778985177310791310092283520660400390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b9863e267620fa38
  have hBridge3 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge10 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130845027352809793551265893121180216778985177310791310092283520660400390625 : Int) * (3382122281544825625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03AtanP4 * (q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F03AtanP4 * (q11EdgeS000G022082F03AtanDown ^ 2)) = q11EdgeS000G022082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03AtanDown ^ 2) 4 q11EdgeS000G022082F03AtanP4 q11EdgeS000G022082F03AtanP5 q11EdgeS000G022082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51f74ec408849e63 : q11EdgeS000G022082F03AtanP6 = N3.frac (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanP6_exact : (q11EdgeS000G022082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G022082F03AtanP6 = N3.frac (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_51f74ec408849e63
  have hBridge2 : q11EdgeS000G022082F03AtanP5 = N3.frac (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aaef3c3071acb890
  have hBridge3 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1839054725 : Int) * (1839054725 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3382122281544825625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F03AtanDown ^ 2) = (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanDown) := pow_two q11EdgeS000G022082F03AtanDown
  have hBridge10 : (q11EdgeS000G022082F03AtanDown ^ 2) = N3.frac (3382122281544825625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442533882439280174530383184158197653945546033095809037698379956160261172334919071197509765625 : Int) * (3382122281544825625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F03AtanP5 * (q11EdgeS000G022082F03AtanDown ^ 2)) = N3.frac (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F03AtanP5 * (q11EdgeS000G022082F03AtanDown ^ 2)) = q11EdgeS000G022082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F03AtanDown ^ 2) 5 q11EdgeS000G022082F03AtanP5 q11EdgeS000G022082F03AtanP6 q11EdgeS000G022082F03AtanP5_exact hBridge19
def q11EdgeS000G022082F03AtanSeries : QI := ⟨((3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Rat) / (9009 * 2 ^ 494)), ((3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G022082F03AtanShifted : QI := ⟨((3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Rat) / (9009 * 2 ^ 494)), ((3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G022082F03AtanPositive : QI := ⟨((68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G022082F03AtanValue : QI := ⟨((859876358517 : Rat) / 549755813888), ((429938179259 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5b3371e83753b6e8 : q11EdgeS000G022082F03AtanSeries.lo = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_006413cf1a64bf84 : q11EdgeS000G022082F03AtanSeries.hi = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanSeries_exact : atser q11EdgeS000G022082F03AtanRatio = q11EdgeS000G022082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082F03AtanRatio q11EdgeS000G022082F03AtanDown q11EdgeS000G022082F03AtanUp q11EdgeS000G022082F03AtanH0 q11EdgeS000G022082F03AtanP6 q11EdgeS000G022082F03AtanSeries
    q11EdgeS000G022082F03AtanDown_exact q11EdgeS000G022082F03AtanUp_exact q11EdgeS000G022082F03AtanH0_exact q11EdgeS000G022082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F03AtanDown = N3.frac (1839054725) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G022082F03AtanUp = N3.frac (7356218901) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082F03AtanH0 = N3.frac (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eaf05a96a676f05c
  have hBridge7 : q11EdgeS000G022082F03AtanP6 = N3.frac (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_51f74ec408849e63
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1839054725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839054725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1839054725 : Int) * (1706573930455588250765149879755041069860386043386793821802411372176190442185341806254346254465922493645690172013169593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (3138482850366170975224133751696690122095798043414538180586532650394356565200792174532090031061607113422888986726882302232976925 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanH0) = N3.frac (3138482850366170975224133751696690122095798043414538180586532650394356565200792174532090031061607113422888986726882302232976925) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1839054725 : Int) * (1496703704136427906964435024247791614009638934928914987568554651178090938835597478409528122325003147125244140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2752520019017099786924804638298390738559802678824988647011266692669794957545291540867128178382175023360550403594970703125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanP6) = N3.frac (2752520019017099786924804638298390738559802678824988647011266692669794957545291540867128178382175023360550403594970703125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2752520019017099786924804638298390738559802678824988647011266692669794957545291540867128178382175023360550403594970703125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2752520019017099786924804638298390738559802678824988647011266692669794957545291540867128178382175023360550403594970703125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanP6) / (13 : Rat)) = N3.frac (2752520019017099786924804638298390738559802678824988647011266692669794957545291540867128178382175023360550403594970703125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((3138482850366170975224133751696690122095798043414538180586532650394356565200792174532090031061607113422888986726882302232976925 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2752520019017099786924804638298390738559802678824988647011266692669794957545291540867128178382175023360550403594970703125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanH0) - ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanP6) / (13 : Rat))) = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((3138482850366170975224133751696690122095798043414538180586532650394356565200792174532090031061607113422888986726882302232976925 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2752520019017099786924804638298390738559802678824988647011266692669794957545291540867128178382175023360550403594970703125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3082781773683121916466865298055344686009469372209010434063664704943117284598929140423145306503280090436333052212241113682035289415495859082645985944025 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanH0) + ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanP6) / (13 : Rat))) = N3.frac (3082781773683121916466865298055344686009469372209010434063664704943117284598929140423145306503280090436333052212241113682035289415495859082645985944025) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7356218901 : Int) * 274877906944 - (1839054725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G022082F03AtanUp - q11EdgeS000G022082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3082781773683121916466865298055344686009469372209010434063664704943117284598929140423145306503280090436333052212241113682035289415495859082645985944025 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanH0) + ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F03AtanUp - q11EdgeS000G022082F03AtanDown)) = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082F03AtanSeries.lo = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b3371e83753b6e8
  have hBridge52 : q11EdgeS000G022082F03AtanSeries.hi = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_006413cf1a64bf84
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanH0) - ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanP6) / (13 : Rat))) = q11EdgeS000G022082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanH0) + ((q11EdgeS000G022082F03AtanDown * q11EdgeS000G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F03AtanUp - q11EdgeS000G022082F03AtanDown)) = q11EdgeS000G022082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_54f71dcbaecd4e87 : q11EdgeS000G022082F03AtanShifted.lo = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbd19d342e610815 : q11EdgeS000G022082F03AtanShifted.hi = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanShifted_exact : atanS q11EdgeS000G022082F03AtanReduced = q11EdgeS000G022082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082F03AtanReduced q11EdgeS000G022082F03AtanRatio q11EdgeS000G022082F03AtanIndex q11EdgeS000G022082F03AtanSeries q11EdgeS000G022082F03AtanShifted
    q11EdgeS000G022082F03AtanIndex_exact q11EdgeS000G022082F03AtanRatio_exact q11EdgeS000G022082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F03AtanSeries.lo = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b3371e83753b6e8
  have hBridge5 : q11EdgeS000G022082F03AtanSeries.hi = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_006413cf1a64bf84
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082F03AtanSeries.lo) = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082F03AtanSeries.hi) = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082F03AtanShifted.lo = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54f71dcbaecd4e87
  have hBridge17 : q11EdgeS000G022082F03AtanShifted.hi = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbd19d342e610815
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082F03AtanSeries.lo) = q11EdgeS000G022082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082F03AtanSeries.hi) = q11EdgeS000G022082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_30d12f183fe2de46 : q11EdgeS000G022082F03AtanPositive.lo = N3.frac (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79ef143987e6961b : q11EdgeS000G022082F03AtanPositive.hi = N3.frac (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F03AtanPositive_exact : atanP q11EdgeS000G022082F03AtanMagnitude = q11EdgeS000G022082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082F03AtanMagnitude q11EdgeS000G022082F03AtanReduced q11EdgeS000G022082F03AtanShifted q11EdgeS000G022082F03AtanPositive
    q11EdgeS000G022082F03AtanReduced_exact q11EdgeS000G022082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F03AtanMagnitude = N3.frac (9845663024833081068247) (65871838550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt7 : (1 : Int) * 65871838550000000000 < (9845663024833081068247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9779791186283081068246 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082F03AtanShifted.lo = N3.frac (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54f71dcbaecd4e87
  have hBridge24 : q11EdgeS000G022082F03AtanShifted.hi = N3.frac (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbd19d342e610815
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (3082781774102199680766329136580711609866303474608495555243315802867977777681705418606415827543002021692671993789003325339689817223701505551266109841881 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F03AtanShifted.hi) = N3.frac (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (3082781773683121916466865294240351939651769067531231205382095141299230771747494875665529670462944279278558976570401458444340707037772999700016591412775 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F03AtanShifted.lo) = N3.frac (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082F03AtanPositive.lo = N3.frac (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30d12f183fe2de46
  have hBridge46 : q11EdgeS000G022082F03AtanPositive.hi = N3.frac (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79ef143987e6961b
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F03AtanShifted.hi) = q11EdgeS000G022082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F03AtanShifted.lo) = q11EdgeS000G022082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082F03AtanValue_exact : atanI q11EdgeS000G022082F03AtanArgument = q11EdgeS000G022082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082F03AtanArgument q11EdgeS000G022082F03AtanMagnitude q11EdgeS000G022082F03AtanPositive q11EdgeS000G022082F03AtanValue
    q11EdgeS000G022082F03AtanMagnitude_exact q11EdgeS000G022082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F03AtanArgument = N3.frac (9845663024833081068247) (65871838550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt7 : (0 : Int) * 65871838550000000000 ≤ (9845663024833081068247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9845663024833081068247 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F03AtanPositive.lo = N3.frac (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30d12f183fe2de46
  have hBridge10 : q11EdgeS000G022082F03AtanPositive.hi = N3.frac (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79ef143987e6961b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719752717034 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26334718586585533605787534704021961902915006269211253265330729590301682629488528080430830715863275285097232005176105239893369869896890681732052233371384978296052645888 rfl
  have hInt13 : (68732273464468796670998472259923266426961753078533574045062053862156992749270460245648624423797462245203588373054876887796399418439190528480599094819053268860235571063 : Int) * 1099511627776 < ((1719752717034 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17608769991221925788769980050988405672849244773396129700435122049174839237741578906543915663041410915182269279937570175208334525251090821899773072228615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G022082F03AtanPositive.lo) = N3.frac (1719752717034) 1099511627776 := root129_rdn_cert (1719752717034 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719752717036 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26334718828167417287524232644623939788368645043535015297509667880095366282715429691959116495936857303490263798347182701827788034179828142237705530666226466087675887615 rfl
  have hInt17 : (68732273464508763041257124776888036877298200931303878907028897412517805982261655469015998159869305542743567792779238295911077136331159863221670200568320893968726728841 : Int) * 1099511627776 ≤ (1719752717036 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17608769749640042107033282110386427787395605999072367668256183759381155584514677295015629882967828896789237486766492713273916360968153361394119774933773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G022082F03AtanPositive.hi) = N3.frac (1719752717036) 1099511627776 := root129_rup_cert (1719752717036 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082F03AtanValue.lo = N3.frac (859876358517) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G022082F03AtanValue.hi = N3.frac (429938179259) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719752717034 : Int) * 549755813888 = (859876358517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082F03AtanPositive.lo) = q11EdgeS000G022082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719752717036 : Int) * 274877906944 = (429938179259 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082F03AtanPositive.hi) = q11EdgeS000G022082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082F03 : EV := ⟨⟨((5106310170289 : Rat) / 1099511627776), ((638288771287 : Rat) / 137438953472)⟩, ⟨((1952655667847 : Rat) / 1099511627776), ((244081958481 : Rat) / 137438953472)⟩, ⟨((859876358517 : Rat) / 549755813888), ((429938179259 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G022082F03AtU_exact : edge q11EdgeS000G022082F03U q11EdgeS000G022082Y = q11EdgeS000G022082F03 := by
  refine q11Edge082_exact q11EdgeS000G022082F03U q11EdgeS000G022082Y q11EdgeS000G022082F03LogArgument q11EdgeS000G022082F03AtanArgument q11EdgeS000G022082F03LogValue q11EdgeS000G022082F03AtanValue q11EdgeS000G022082F03
    q11EdgeS000G022082F03LogArgument_exact q11EdgeS000G022082F03AtanArgument_exact q11EdgeS000G022082F03LogValue_exact q11EdgeS000G022082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F03U = N3.frac (29536989074499243204741) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (29536989074499243204741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29536989074499243204741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082F03LogValue.lo = N3.frac (1952655667847) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G022082F03LogValue.hi = N3.frac (244081958481) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952655667847 : Int) * (1099511627776 : Int) = (1952655667847 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.lo) = N3.frac (1952655667847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (244081958481 : Int) * (137438953472 : Int) = (244081958481 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.hi) = N3.frac (244081958481) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082F03AtanValue.lo = N3.frac (859876358517) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G022082F03AtanValue.hi = N3.frac (429938179259) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952655667847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853144040071 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.lo) - (1 : Rat)) = N3.frac (853144040071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29536989074499243204741 : Int) * (853144040071 : Int) * (5499195712891510725453723729920000 : Int) = (25199306190551271548924730161176611 : Int) * 5001489364887230045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.lo) - (1 : Rat))) = N3.frac (25199306190551271548924730161176611) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (859876358517 : Int) * (4296246650696492754260721664 : Int) = (265507671849345662954765625 : Int) * 1000297872977446009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.lo) = N3.frac (265507671849345662954765625) (4296246650696492754260721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25199306190551271548924730161176611 : Int) * 4296246650696492754260721664 + (265507671849345662954765625 : Int) * 5499195712891510725453723729920000) * (5499195712891510725453723729920000 : Int) = (25539156010518433997506830161176611 : Int) * 5499195712891510725453723729920000 * 4296246650696492754260721664 := rfl
  have hBridge57 : ((q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.lo)) = N3.frac (25539156010518433997506830161176611) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((244081958481 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (106643005009 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.hi) - (1 : Rat)) = N3.frac (106643005009) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29536989074499243204741 : Int) * (106643005009 : Int) * (687399464111438840681715466240000 : Int) = (3149913273822601067249903675547669 : Int) * 5001489364887230045000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.hi) - (1 : Rat))) = N3.frac (3149913273822601067249903675547669) (687399464111438840681715466240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148123325348246377130360832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (429938179259 : Int) * (2148123325348246377130360832 : Int) = (132753835924827218598984375 : Int) * 1000297872977446009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.hi) = N3.frac (132753835924827218598984375) (2148123325348246377130360832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148123325348246377130360832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3149913273822601067249903675547669 : Int) * 2148123325348246377130360832 + (132753835924827218598984375 : Int) * 687399464111438840681715466240000) * (687399464111438840681715466240000 : Int) = (3192394501318545777201578675547669 : Int) * 687399464111438840681715466240000 * 2148123325348246377130360832 := rfl
  have hBridge77 : ((q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.hi)) = N3.frac (3192394501318545777201578675547669) (687399464111438840681715466240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499195712891510725453723729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5106310170289 : Int) * 5499195712891510725453723729920000 ≤ (25539156010518433997506830161176611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2748657179079610076312555682267136 rfl
  have hInt80 : (25539156010518433997506830161176611 : Int) * 1099511627776 < ((5106310170289 : Int)+1) * 5499195712891510725453723729920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750538533811900649141168047652863 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.lo))) = N3.frac (5106310170289) 1099511627776 := root129_rdn_cert (5106310170289 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687399464111438840681715466240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5106310170296 : Int)-1) * 687399464111438840681715466240000 < (3192394501318545777201578675547669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333038369150923319637987131654143 rfl
  have hInt84 : (3192394501318545777201578675547669 : Int) * 1099511627776 ≤ (5106310170296 : Int) * 687399464111438840681715466240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354361094960515521043728334585856 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.hi))) = N3.frac (5106310170296) 1099511627776 := root129_rup_cert (5106310170296 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082F03.g.lo = N3.frac (5106310170289) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5106310170289 : Int) * 1099511627776 = (5106310170289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.lo))) = q11EdgeS000G022082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082F03.g.hi = N3.frac (638288771287) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5106310170296 : Int) * 137438953472 = (638288771287 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F03AtanValue.hi))) = q11EdgeS000G022082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082F03.l.lo = N3.frac (1952655667847) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952655667847 : Int) * 1099511627776 = (1952655667847 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.lo) = q11EdgeS000G022082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082F03.l.hi = N3.frac (244081958481) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (244081958481 : Int) * 137438953472 = (244081958481 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F03LogValue.hi) = q11EdgeS000G022082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082F03.a.lo = N3.frac (859876358517) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859876358517 : Int) * 549755813888 = (859876358517 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G022082F03AtanValue.lo = q11EdgeS000G022082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082F03.a.hi = N3.frac (429938179259) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429938179259 : Int) * 274877906944 = (429938179259 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G022082F03AtanValue.hi = q11EdgeS000G022082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082F03_exact : edge (q11EdgeS000G022082X + frequencyEdge 3) q11EdgeS000G022082Y = q11EdgeS000G022082F03 := by
  rw [q11EdgeS000G022082F03U_exact]
  exact q11EdgeS000G022082F03AtU_exact

end Li2Lean.P0.Q11Data
end
