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
def q11EdgeS000G022082P06U : Rat := ((7030286932506708002241 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082P06LogArgument : Rat := ((49463986245400193312168711028759065261022081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082P06AtanArgument : Rat := ((2343428977502236000747 : Rat) / 65871838550000000000)
theorem q11EdgeS000G022082P06U_exact : q11EdgeS000G022082X - pinnedEdge 6 = q11EdgeS000G022082P06U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (32 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (7030286932506708002241 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 6) = N3.frac (7030286932506708002241) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P06U = N3.frac (7030286932506708002241) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7030286932506708002241 : Int) * 5001489364887230045000 = (7030286932506708002241 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 6) = q11EdgeS000G022082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P06LogArgument_exact : q11EdgeS000G022082P06U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P06LogArgument := by
  have hBridge1 : q11EdgeS000G022082P06U = N3.frac (7030286932506708002241) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7030286932506708002241 : Int) * (7030286932506708002241 : Int) * (25014895867080067763764659912750702025000000 : Int) = (49424934353374577917246211028759065261022081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082P06U * q11EdgeS000G022082P06U) = N3.frac (49424934353374577917246211028759065261022081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06U ^ 2) = (q11EdgeS000G022082P06U * q11EdgeS000G022082P06U) := pow_two q11EdgeS000G022082P06U
  have hBridge8 : (q11EdgeS000G022082P06U ^ 2) = N3.frac (49424934353374577917246211028759065261022081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49424934353374577917246211028759065261022081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (49463986245400193312168711028759065261022081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P06U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (49463986245400193312168711028759065261022081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P06LogArgument = N3.frac (49463986245400193312168711028759065261022081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49463986245400193312168711028759065261022081 : Int) * 25014895867080067763764659912750702025000000 = (49463986245400193312168711028759065261022081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082P06U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P06AtanArgument_exact : q11EdgeS000G022082P06U / q11EdgeS000G022082Y = q11EdgeS000G022082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P06U = N3.frac (7030286932506708002241) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7030286932506708002241 : Int) * 1000297872977446009 * (65871838550000000000 : Int) = (2343428977502236000747 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P06U / q11EdgeS000G022082Y) = N3.frac (2343428977502236000747) (65871838550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P06AtanArgument = N3.frac (2343428977502236000747) (65871838550000000000) := rfl
  have hInt10 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2343428977502236000747 : Int) * 65871838550000000000 = (2343428977502236000747 : Int) * 65871838550000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P06U / q11EdgeS000G022082Y) = q11EdgeS000G022082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P06LogK : Int := 1
def q11EdgeS000G022082P06LogDown : Rat := ((1087076842573 : Rat) / 1099511627776)
def q11EdgeS000G022082P06LogUp : Rat := ((543538421287 : Rat) / 549755813888)
def q11EdgeS000G022082P06LogY : Rat := ((-12434785203 : Rat) / 2186588470349)
theorem q11EdgeS000G022082P06LogK_exact : logRed q11EdgeS000G022082P06LogArgument = q11EdgeS000G022082P06LogK := by
  have hBridge1 : q11EdgeS000G022082P06LogArgument = N3.frac (49463986245400193312168711028759065261022081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2200846366255002114424784667564523047752321 : Int) * 49463986245400193312168711028759065261022081 + (-4351912355227553858393867594810804971602488 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P06LogArgument.num = (49463986245400193312168711028759065261022081 : Int) ∧ q11EdgeS000G022082P06LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (2200846366255002114424784667564523047752321) (-4351912355227553858393867594810804971602488) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49463986245400193312168711028759065261022081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49463986245400193312168711028759065261022081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49463986245400193312168711028759065261022081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50029791734160135527529319825501404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49463986245400193312168711028759065261022081 : Int) * 1 * (50029791734160135527529319825501404050000000 : Int) = (49463986245400193312168711028759065261022081 : Int) * 25014895867080067763764659912750702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P06LogArgument / pow2z (1 : Int)) = N3.frac (49463986245400193312168711028759065261022081) (50029791734160135527529319825501404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50029791734160135527529319825501404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50029791734160135527529319825501404049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49463986245400193312168711028759065261022081 : Int) * 3 ≤ (4 : Int) * 50029791734160135527529319825501404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51727208200439962173611146215728420416933757 rfl
  have hBridge42 : (q11EdgeS000G022082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50029791734160135527529319825501404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50029791734160135527529319825501404049999999 rfl
  have hInt45 : (2 : Int) * 50029791734160135527529319825501404050000000 ≤ (49463986245400193312168711028759065261022081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48332375267880308881447493435274387683066243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49463986245400193312168711028759065261022081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G022082P06LogDown_exact : rdn (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK) = q11EdgeS000G022082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogArgument = N3.frac (49463986245400193312168711028759065261022081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50029791734160135527529319825501404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49463986245400193312168711028759065261022081 : Int) * 1 * (50029791734160135527529319825501404050000000 : Int) = (49463986245400193312168711028759065261022081 : Int) * 25014895867080067763764659912750702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK) = N3.frac (49463986245400193312168711028759065261022081) (50029791734160135527529319825501404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50029791734160135527529319825501404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087076842573 : Int) * 50029791734160135527529319825501404050000000 ≤ (49463986245400193312168711028759065261022081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14066825975353656378285753210287985138921856 rfl
  have hInt18 : (49463986245400193312168711028759065261022081 : Int) * 1099511627776 < ((1087076842573 : Int)+1) * 50029791734160135527529319825501404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35962965758806479149243566615213418911078143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK)) = N3.frac (1087076842573) 1099511627776 := root129_rdn_cert (1087076842573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P06LogDown = N3.frac (1087076842573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087076842573 : Int) * 1099511627776 = (1087076842573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK)) = q11EdgeS000G022082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P06LogUp_exact : rup (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK) = q11EdgeS000G022082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogArgument = N3.frac (49463986245400193312168711028759065261022081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50029791734160135527529319825501404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49463986245400193312168711028759065261022081 : Int) * 1 * (50029791734160135527529319825501404050000000 : Int) = (49463986245400193312168711028759065261022081 : Int) * 25014895867080067763764659912750702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK) = N3.frac (49463986245400193312168711028759065261022081) (50029791734160135527529319825501404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50029791734160135527529319825501404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087076842574 : Int)-1) * 50029791734160135527529319825501404050000000 < (49463986245400193312168711028759065261022081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14066825975353656378285753210287985138921855 rfl
  have hInt18 : (49463986245400193312168711028759065261022081 : Int) * 1099511627776 ≤ (1087076842574 : Int) * 50029791734160135527529319825501404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35962965758806479149243566615213418911078144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK)) = N3.frac (1087076842574) 1099511627776 := root129_rup_cert (1087076842574 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P06LogUp = N3.frac (543538421287) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087076842574 : Int) * 549755813888 = (543538421287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P06LogArgument / pow2z q11EdgeS000G022082P06LogK)) = q11EdgeS000G022082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P06LogY_exact : logCoordinate q11EdgeS000G022082P06LogDown = q11EdgeS000G022082P06LogY := by
  have hBridge1 : q11EdgeS000G022082P06LogDown = N3.frac (1087076842573) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087076842573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12434785203 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P06LogDown - (1 : Rat)) = N3.frac (-12434785203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087076842573 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186588470349 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P06LogDown + (1 : Rat)) = N3.frac (2186588470349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12434785203 : Int) * 1099511627776 * (2186588470349 : Int) = (-12434785203 : Int) * 1099511627776 * (2186588470349 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P06LogDown - (1 : Rat)) / (q11EdgeS000G022082P06LogDown + (1 : Rat))) = N3.frac (-12434785203) (2186588470349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P06LogDown = ((q11EdgeS000G022082P06LogDown - (1 : Rat)) / (q11EdgeS000G022082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P06LogDown = N3.frac (-12434785203) (2186588470349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt23 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12434785203 : Int) * 2186588470349 = (-12434785203 : Int) * 2186588470349 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P06LogDown = q11EdgeS000G022082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P06LogH0 : Rat := ((961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252 : Rat) / 961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385)
def q11EdgeS000G022082P06LogH1 : Rat := ((201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089 : Rat) / 603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155)
def q11EdgeS000G022082P06LogH2 : Rat := ((8415948714271762637385859792671780125237734651083561518946423523120910080352 : Rat) / 42078771521797558740275113374280977810592087140527449288794141375129772179385)
def q11EdgeS000G022082P06LogH3 : Rat := ((251461686801162024677970904304117517826810736943655 : Rat) / 1760187531602901263659890159526694892493185781477277)
def q11EdgeS000G022082P06LogH4 : Rat := ((52594252140242378903760692 : Rat) / 473335744727654785565998299)
def q11EdgeS000G022082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P06LogP1 : Rat := ((154623883044747751209 : Rat) / 4781169138663179652181801)
def q11EdgeS000G022082P06LogP2 : Rat := ((23908545207835831096909410332262560961681 : Rat) / 22859578332505211216362209863983050551859555603601)
def q11EdgeS000G022082P06LogP3 : Rat := ((3696832097986471863465649292055005213778309531301497170422329 : Rat) / 109295510446227425299415878894236306001537888676694673477387380195142265401)
def q11EdgeS000G022082P06LogP4 : Rat := ((571618533955129683981448683447785446778171674555097189991486053234782851550345761 : Rat) / 522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201)
def q11EdgeS000G022082P06LogP5 : Rat := ((88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049 : Rat) / 2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001)
def q11EdgeS000G022082P06LogP6 : Rat := ((13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241 : Rat) / 11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801)
theorem q11EdgeS000G022082P06LogH6_exact : hsum (q11EdgeS000G022082P06LogY ^ 2) 6 0 = q11EdgeS000G022082P06LogH6 := by
  have hBridge1 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt2 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge6 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge8 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P06LogH5_exact : hsum (q11EdgeS000G022082P06LogY ^ 2) 5 1 = q11EdgeS000G022082P06LogH5 := by
  have hBridge1 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt2 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge6 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge8 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154623883044747751209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4781169138663179652181801 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH6)) = q11EdgeS000G022082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 5 0 q11EdgeS000G022082P06LogH6 q11EdgeS000G022082P06LogH5 q11EdgeS000G022082P06LogH6_exact hBridge32
theorem q11EdgeS000G022082P06LogH4_exact : hsum (q11EdgeS000G022082P06LogY ^ 2) 4 2 = q11EdgeS000G022082P06LogH4 := by
  have hBridge1 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt2 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge6 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge8 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogH4 = N3.frac (52594252140242378903760692) (473335744727654785565998299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52592860525294976173999811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154623883044747751209 : Int) * (1 : Int) * (52592860525294976173999811 : Int) = (154623883044747751209 : Int) * 4781169138663179652181801 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH5) = N3.frac (154623883044747751209) (52592860525294976173999811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52592860525294976173999811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473335744727654785565998299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52592860525294976173999811 + (154623883044747751209 : Int) * 9) * (473335744727654785565998299 : Int) = (52594252140242378903760692 : Int) * 9 * 52592860525294976173999811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH5)) = N3.frac (52594252140242378903760692) (473335744727654785565998299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473335744727654785565998299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473335744727654785565998299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52594252140242378903760692 : Int) * 473335744727654785565998299 = (52594252140242378903760692 : Int) * 473335744727654785565998299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH5)) = q11EdgeS000G022082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 4 1 q11EdgeS000G022082P06LogH5 q11EdgeS000G022082P06LogH4 q11EdgeS000G022082P06LogH5_exact hBridge32
theorem q11EdgeS000G022082P06LogH3_exact : hsum (q11EdgeS000G022082P06LogY ^ 2) 3 3 = q11EdgeS000G022082P06LogH3 := by
  have hBridge1 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt2 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge6 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge8 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogH3 = N3.frac (251461686801162024677970904304117517826810736943655) (1760187531602901263659890159526694892493185781477277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P06LogH4 = N3.frac (52594252140242378903760692) (473335744727654785565998299) := rfl
  have hInt19 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473335744727654785565998299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251455361657557323379984308503813556070455111639611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154623883044747751209 : Int) * (52594252140242378903760692 : Int) * (251455361657557323379984308503813556070455111639611 : Int) = (903591943528756855227971471994536622232186292 : Int) * 4781169138663179652181801 * 473335744727654785565998299 := rfl
  have hBridge23 : ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH4) = N3.frac (903591943528756855227971471994536622232186292) (251455361657557323379984308503813556070455111639611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251455361657557323379984308503813556070455111639611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1760187531602901263659890159526694892493185781477277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251455361657557323379984308503813556070455111639611 + (903591943528756855227971471994536622232186292 : Int) * 7) * (1760187531602901263659890159526694892493185781477277 : Int) = (251461686801162024677970904304117517826810736943655 : Int) * 7 * 251455361657557323379984308503813556070455111639611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH4)) = N3.frac (251461686801162024677970904304117517826810736943655) (1760187531602901263659890159526694892493185781477277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1760187531602901263659890159526694892493185781477277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1760187531602901263659890159526694892493185781477277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251461686801162024677970904304117517826810736943655 : Int) * 1760187531602901263659890159526694892493185781477277 = (251461686801162024677970904304117517826810736943655 : Int) * 1760187531602901263659890159526694892493185781477277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH4)) = q11EdgeS000G022082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 3 2 q11EdgeS000G022082P06LogH4 q11EdgeS000G022082P06LogH3 q11EdgeS000G022082P06LogH4_exact hBridge32
theorem q11EdgeS000G022082P06LogH2_exact : hsum (q11EdgeS000G022082P06LogY ^ 2) 2 4 = q11EdgeS000G022082P06LogH2 := by
  have hBridge1 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt2 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge6 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge8 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogH2 = N3.frac (8415948714271762637385859792671780125237734651083561518946423523120910080352) (42078771521797558740275113374280977810592087140527449288794141375129772179385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P06LogH3 = N3.frac (251461686801162024677970904304117517826810736943655) (1760187531602901263659890159526694892493185781477277) := rfl
  have hInt19 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1760187531602901263659890159526694892493185781477277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8415754304359511748055022674856195562118417428105489857758828275025954435877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154623883044747751209 : Int) * (251461686801162024677970904304117517826810736943655 : Int) * (8415754304359511748055022674856195562118417428105489857758828275025954435877 : Int) = (38881982450177866167423563116912623863444595614332237519049618991128895 : Int) * 4781169138663179652181801 * 1760187531602901263659890159526694892493185781477277 := rfl
  have hBridge23 : ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH3) = N3.frac (38881982450177866167423563116912623863444595614332237519049618991128895) (8415754304359511748055022674856195562118417428105489857758828275025954435877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8415754304359511748055022674856195562118417428105489857758828275025954435877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42078771521797558740275113374280977810592087140527449288794141375129772179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8415754304359511748055022674856195562118417428105489857758828275025954435877 + (38881982450177866167423563116912623863444595614332237519049618991128895 : Int) * 5) * (42078771521797558740275113374280977810592087140527449288794141375129772179385 : Int) = (8415948714271762637385859792671780125237734651083561518946423523120910080352 : Int) * 5 * 8415754304359511748055022674856195562118417428105489857758828275025954435877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH3)) = N3.frac (8415948714271762637385859792671780125237734651083561518946423523120910080352) (42078771521797558740275113374280977810592087140527449288794141375129772179385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42078771521797558740275113374280977810592087140527449288794141375129772179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42078771521797558740275113374280977810592087140527449288794141375129772179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8415948714271762637385859792671780125237734651083561518946423523120910080352 : Int) * 42078771521797558740275113374280977810592087140527449288794141375129772179385 = (8415948714271762637385859792671780125237734651083561518946423523120910080352 : Int) * 42078771521797558740275113374280977810592087140527449288794141375129772179385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH3)) = q11EdgeS000G022082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 2 3 q11EdgeS000G022082P06LogH3 q11EdgeS000G022082P06LogH2 q11EdgeS000G022082P06LogH3_exact hBridge32
theorem q11EdgeS000G022082P06LogH1_exact : hsum (q11EdgeS000G022082P06LogY ^ 2) 1 5 = q11EdgeS000G022082P06LogH1 := by
  have hBridge1 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt2 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge6 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge8 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogH1 = N3.frac (201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089) (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P06LogH2 = N3.frac (8415948714271762637385859792671780125237734651083561518946423523120910080352) (42078771521797558740275113374280977810592087140527449288794141375129772179385) := rfl
  have hInt19 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42078771521797558740275113374280977810592087140527449288794141375129772179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201185723792877567194808707855822780096822657044502347892194718928004524473995989285033793586004372385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154623883044747751209 : Int) * (8415948714271762637385859792671780125237734651083561518946423523120910080352 : Int) * (201185723792877567194808707855822780096822657044502347892194718928004524473995989285033793586004372385 : Int) = (1301306669706152235500858872548129723623517968313479451674319707226956094730827990317251495145568 : Int) * 4781169138663179652181801 * 42078771521797558740275113374280977810592087140527449288794141375129772179385 := rfl
  have hBridge23 : ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH2) = N3.frac (1301306669706152235500858872548129723623517968313479451674319707226956094730827990317251495145568) (201185723792877567194808707855822780096822657044502347892194718928004524473995989285033793586004372385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201185723792877567194808707855822780096822657044502347892194718928004524473995989285033793586004372385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201185723792877567194808707855822780096822657044502347892194718928004524473995989285033793586004372385 + (1301306669706152235500858872548129723623517968313479451674319707226956094730827990317251495145568 : Int) * 3) * (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 : Int) = (201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089 : Int) * 3 * 201185723792877567194808707855822780096822657044502347892194718928004524473995989285033793586004372385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH2)) = N3.frac (201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089) (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089 : Int) * 603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 = (201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089 : Int) * 603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH2)) = q11EdgeS000G022082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 1 4 q11EdgeS000G022082P06LogH2 q11EdgeS000G022082P06LogH1 q11EdgeS000G022082P06LogH2_exact hBridge32
theorem q11EdgeS000G022082P06LogH0_exact : hsum (q11EdgeS000G022082P06LogY ^ 2) 0 6 = q11EdgeS000G022082P06LogH0 := by
  have hBridge1 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt2 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge6 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge8 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P06LogH0 = N3.frac (961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252) (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P06LogH1 = N3.frac (201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089) (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155) := rfl
  have hInt19 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154623883044747751209 : Int) * (201189627712886685651515210432440424485993527598407288330549741887126205342280181769004745340489809089 : Int) * (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) = (10369573821764577293721750587789546770167574589248996538442664406034323461747665125236641010847804418435504186104826312867 : Int) * 4781169138663179652181801 * 603557171378632701584426123567468340290467971133507043676584156784013573421987967855101380758013117155 := rfl
  have hBridge23 : ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH1) = N3.frac (10369573821764577293721750587789546770167574589248996538442664406034323461747665125236641010847804418435504186104826312867) (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 + (10369573821764577293721750587789546770167574589248996538442664406034323461747665125236641010847804418435504186104826312867 : Int) * 1) * (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) = (961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252 : Int) * 1 * 961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH1)) = N3.frac (961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252) (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252 : Int) * 961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 = (961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252 : Int) * 961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P06LogY ^ 2) * q11EdgeS000G022082P06LogH1)) = q11EdgeS000G022082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 0 5 q11EdgeS000G022082P06LogH1 q11EdgeS000G022082P06LogH0 q11EdgeS000G022082P06LogH1_exact hBridge32
theorem q11EdgeS000G022082P06LogP0_exact : (q11EdgeS000G022082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P06LogP0 := by
  have hBridge1 : q11EdgeS000G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P06LogP1_exact : (q11EdgeS000G022082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P06LogP1 := by
  have hBridge1 : q11EdgeS000G022082P06LogP1 = N3.frac (154623883044747751209) (4781169138663179652181801) := rfl
  have hBridge2 : q11EdgeS000G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt4 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge8 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge10 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (154623883044747751209 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 1 * 4781169138663179652181801 := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogP0 * (q11EdgeS000G022082P06LogY ^ 2)) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154623883044747751209 : Int) * 4781169138663179652181801 = (154623883044747751209 : Int) * 4781169138663179652181801 := rfl
  have hBridge19 : (q11EdgeS000G022082P06LogP0 * (q11EdgeS000G022082P06LogY ^ 2)) = q11EdgeS000G022082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 0 q11EdgeS000G022082P06LogP0 q11EdgeS000G022082P06LogP1 q11EdgeS000G022082P06LogP0_exact hBridge19
theorem q11EdgeS000G022082P06LogP2_exact : (q11EdgeS000G022082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P06LogP2 := by
  have hBridge1 : q11EdgeS000G022082P06LogP2 = N3.frac (23908545207835831096909410332262560961681) (22859578332505211216362209863983050551859555603601) := rfl
  have hBridge2 : q11EdgeS000G022082P06LogP1 = N3.frac (154623883044747751209) (4781169138663179652181801) := rfl
  have hBridge3 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt4 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge8 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge10 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge9.trans hBridge8
  have hInt11 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22859578332505211216362209863983050551859555603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154623883044747751209 : Int) * (154623883044747751209 : Int) * (22859578332505211216362209863983050551859555603601 : Int) = (23908545207835831096909410332262560961681 : Int) * 4781169138663179652181801 * 4781169138663179652181801 := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogP1 * (q11EdgeS000G022082P06LogY ^ 2)) = N3.frac (23908545207835831096909410332262560961681) (22859578332505211216362209863983050551859555603601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22859578332505211216362209863983050551859555603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22859578332505211216362209863983050551859555603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23908545207835831096909410332262560961681 : Int) * 22859578332505211216362209863983050551859555603601 = (23908545207835831096909410332262560961681 : Int) * 22859578332505211216362209863983050551859555603601 := rfl
  have hBridge19 : (q11EdgeS000G022082P06LogP1 * (q11EdgeS000G022082P06LogY ^ 2)) = q11EdgeS000G022082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 1 q11EdgeS000G022082P06LogP1 q11EdgeS000G022082P06LogP2 q11EdgeS000G022082P06LogP1_exact hBridge19
theorem q11EdgeS000G022082P06LogP3_exact : (q11EdgeS000G022082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P06LogP3 := by
  have hBridge1 : q11EdgeS000G022082P06LogP3 = N3.frac (3696832097986471863465649292055005213778309531301497170422329) (109295510446227425299415878894236306001537888676694673477387380195142265401) := rfl
  have hBridge2 : q11EdgeS000G022082P06LogP2 = N3.frac (23908545207835831096909410332262560961681) (22859578332505211216362209863983050551859555603601) := rfl
  have hBridge3 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt4 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge8 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge10 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge9.trans hBridge8
  have hInt11 : (22859578332505211216362209863983050551859555603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109295510446227425299415878894236306001537888676694673477387380195142265401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23908545207835831096909410332262560961681 : Int) * (154623883044747751209 : Int) * (109295510446227425299415878894236306001537888676694673477387380195142265401 : Int) = (3696832097986471863465649292055005213778309531301497170422329 : Int) * 22859578332505211216362209863983050551859555603601 * 4781169138663179652181801 := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogP2 * (q11EdgeS000G022082P06LogY ^ 2)) = N3.frac (3696832097986471863465649292055005213778309531301497170422329) (109295510446227425299415878894236306001537888676694673477387380195142265401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109295510446227425299415878894236306001537888676694673477387380195142265401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109295510446227425299415878894236306001537888676694673477387380195142265401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3696832097986471863465649292055005213778309531301497170422329 : Int) * 109295510446227425299415878894236306001537888676694673477387380195142265401 = (3696832097986471863465649292055005213778309531301497170422329 : Int) * 109295510446227425299415878894236306001537888676694673477387380195142265401 := rfl
  have hBridge19 : (q11EdgeS000G022082P06LogP2 * (q11EdgeS000G022082P06LogY ^ 2)) = q11EdgeS000G022082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 2 q11EdgeS000G022082P06LogP2 q11EdgeS000G022082P06LogP3 q11EdgeS000G022082P06LogP2_exact hBridge19
theorem q11EdgeS000G022082P06LogP4_exact : (q11EdgeS000G022082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P06LogP4 := by
  have hBridge1 : q11EdgeS000G022082P06LogP4 = N3.frac (571618533955129683981448683447785446778171674555097189991486053234782851550345761) (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201) := rfl
  have hBridge2 : q11EdgeS000G022082P06LogP3 = N3.frac (3696832097986471863465649292055005213778309531301497170422329) (109295510446227425299415878894236306001537888676694673477387380195142265401) := rfl
  have hBridge3 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt4 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge8 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge10 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge9.trans hBridge8
  have hInt11 : (109295510446227425299415878894236306001537888676694673477387380195142265401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3696832097986471863465649292055005213778309531301497170422329 : Int) * (154623883044747751209 : Int) * (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 : Int) = (571618533955129683981448683447785446778171674555097189991486053234782851550345761 : Int) * 109295510446227425299415878894236306001537888676694673477387380195142265401 * 4781169138663179652181801 := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogP3 * (q11EdgeS000G022082P06LogY ^ 2)) = N3.frac (571618533955129683981448683447785446778171674555097189991486053234782851550345761) (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (571618533955129683981448683447785446778171674555097189991486053234782851550345761 : Int) * 522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 = (571618533955129683981448683447785446778171674555097189991486053234782851550345761 : Int) * 522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 := rfl
  have hBridge19 : (q11EdgeS000G022082P06LogP3 * (q11EdgeS000G022082P06LogY ^ 2)) = q11EdgeS000G022082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 3 q11EdgeS000G022082P06LogP3 q11EdgeS000G022082P06LogP4 q11EdgeS000G022082P06LogP3_exact hBridge19
theorem q11EdgeS000G022082P06LogP5_exact : (q11EdgeS000G022082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P06LogP5 := by
  have hBridge1 : q11EdgeS000G022082P06LogP5 = N3.frac (88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049) (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001) := rfl
  have hBridge2 : q11EdgeS000G022082P06LogP4 = N3.frac (571618533955129683981448683447785446778171674555097189991486053234782851550345761) (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201) := rfl
  have hBridge3 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt4 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge8 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge10 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge9.trans hBridge8
  have hInt11 : (522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (571618533955129683981448683447785446778171674555097189991486053234782851550345761 : Int) * (154623883044747751209 : Int) * (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 : Int) = (88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049 : Int) * 522560321539941732973529111313825402848890018297408695823882386825985777854535037103983879444167201 * 4781169138663179652181801 := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogP4 * (q11EdgeS000G022082P06LogY ^ 2)) = N3.frac (88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049) (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049 : Int) * 2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 = (88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049 : Int) * 2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 := rfl
  have hBridge19 : (q11EdgeS000G022082P06LogP4 * (q11EdgeS000G022082P06LogY ^ 2)) = q11EdgeS000G022082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 4 q11EdgeS000G022082P06LogP4 q11EdgeS000G022082P06LogP5 q11EdgeS000G022082P06LogP4_exact hBridge19
theorem q11EdgeS000G022082P06LogP6_exact : (q11EdgeS000G022082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P06LogP6 := by
  have hBridge1 : q11EdgeS000G022082P06LogP6 = N3.frac (13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241) (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801) := rfl
  have hBridge2 : q11EdgeS000G022082P06LogP5 = N3.frac (88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049) (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001) := rfl
  have hBridge3 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hInt4 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge8 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge10 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge9.trans hBridge8
  have hInt11 : (2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88385877340488143449651957268067071790052843474761961663754715312060857906870424264724415051155775049 : Int) * (154623883044747751209 : Int) * (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 : Int) = (13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241 : Int) * 2498449282436677420294143009548173557070822792455877224830056136848924350398691047263123514176124256796976869055823093309001 * 4781169138663179652181801 := rfl
  have hBridge15 : (q11EdgeS000G022082P06LogP5 * (q11EdgeS000G022082P06LogY ^ 2)) = N3.frac (13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241) (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241 : Int) * 11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 = (13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241 : Int) * 11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 := rfl
  have hBridge19 : (q11EdgeS000G022082P06LogP5 * (q11EdgeS000G022082P06LogY ^ 2)) = q11EdgeS000G022082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06LogY ^ 2) 5 q11EdgeS000G022082P06LogP5 q11EdgeS000G022082P06LogP6 q11EdgeS000G022082P06LogP5_exact hBridge19
def q11EdgeS000G022082P06LogPositive : QI := ⟨((749617750099 : Rat) / 1099511627776), ((749617750101 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P06LogPositive_exact : logPos q11EdgeS000G022082P06LogArgument q11EdgeS000G022082P06LogK = q11EdgeS000G022082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P06LogArgument q11EdgeS000G022082P06LogK q11EdgeS000G022082P06LogDown q11EdgeS000G022082P06LogUp q11EdgeS000G022082P06LogY q11EdgeS000G022082P06LogH0 q11EdgeS000G022082P06LogP6 q11EdgeS000G022082P06LogPositive
    q11EdgeS000G022082P06LogDown_exact q11EdgeS000G022082P06LogUp_exact q11EdgeS000G022082P06LogY_exact q11EdgeS000G022082P06LogH0_exact q11EdgeS000G022082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P06LogDown = N3.frac (1087076842573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082P06LogUp = N3.frac (543538421287) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G022082P06LogY = N3.frac (-12434785203) (2186588470349) := rfl
  have hBridge7 : q11EdgeS000G022082P06LogH0 = N3.frac (961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252) (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385) := rfl
  have hBridge8 : q11EdgeS000G022082P06LogP6 = N3.frac (13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241) (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087076842573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087076842572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186588470349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186588470348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12434785203 : Int) * 1 < (0 : Int) * 2186588470349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12434785202 rfl
  have hBridge16 : q11EdgeS000G022082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082P06LogY) = N3.frac (12434785203) (2186588470349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12434785203) (2186588470349))
  have hInt18 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12434785203 : Int) * (961913343311942571390538780426634609019036942670101980556110055351241909226957800861427789598818686671254530090677995750278252 : Int) * (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 : Int) = (-11961185807983602499912842761046782063317610920024543418320111027521133860528844030857102931556387911299609156218280989793256891102305156 : Int) * 2186588470349 * 961902973738120806813245058676046819472266775095512731559571612686835874903496053196302552957807838866836094586491890923965385 := rfl
  have hBridge22 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0) = N3.frac (-11961185807983602499912842761046782063317610920024543418320111027521133860528844030857102931556387911299609156218280989793256891102305156) (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11961185807983602499912842761046782063317610920024543418320111027521133860528844030857102931556387911299609156218280989793256891102305156 : Int) * (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 : Int) = (-23922371615967204999825685522093564126635221840049086836640222055042267721057688061714205863112775822599218312436561979586513782204610312 : Int) * 1 * 2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) = N3.frac (-23922371615967204999825685522093564126635221840049086836640222055042267721057688061714205863112775822599218312436561979586513782204610312) (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26119911385308281098983469313408550449832069114973024085518407103063380671988279046195887602694742223264155564611171842943905053780109793224662833912549934559549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12434785203 : Int) * (13666567560703059105267554657037931346089096082045333933918561772136898295456279444352847216911514455608068896796221784241 : Int) * (26119911385308281098983469313408550449832069114973024085518407103063380671988279046195887602694742223264155564611171842943905053780109793224662833912549934559549 : Int) = (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923 : Int) * 2186588470349 * 11945508603701408247292037461033364625731985525649717313778141234118374995950182693778346797267297028698714807361679893599127398176582505834321690801 := rfl
  have hBridge32 : ((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) = N3.frac (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923) (26119911385308281098983469313408550449832069114973024085518407103063380671988279046195887602694742223264155564611171842943905053780109793224662833912549934559549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186588470349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12434785203 : Int) * (-12434785203 : Int) * (4781169138663179652181801 : Int) = (154623883044747751209 : Int) * 2186588470349 * 2186588470349 := rfl
  have hBridge37 : (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) = N3.frac (154623883044747751209) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082P06LogY ^ 2) = (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogY) := pow_two q11EdgeS000G022082P06LogY
  have hBridge39 : (q11EdgeS000G022082P06LogY ^ 2) = N3.frac (154623883044747751209) (4781169138663179652181801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4781169138663179652181801 - (154623883044747751209 : Int) * 1) * (4781169138663179652181801 : Int) = (4781014514780134904430592 : Int) * 1 * 4781169138663179652181801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2)) = N3.frac (4781014514780134904430592) (4781169138663179652181801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26119911385308281098983469313408550449832069114973024085518407103063380671988279046195887602694742223264155564611171842943905053780109793224662833912549934559549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4781169138663179652181801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26119066662604262657717689894632861859597006166726727322260176578386984904583894719150883371540927121752399341794569753575540708774797629823261046981132296388608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4781014514780134904430592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923 : Int) * 4781169138663179652181801 * (26119066662604262657717689894632861859597006166726727322260176578386984904583894719150883371540927121752399341794569753575540708774797629823261046981132296388608 : Int) = (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923 : Int) * 26119911385308281098983469313408550449832069114973024085518407103063380671988279046195887602694742223264155564611171842943905053780109793224662833912549934559549 * (4781014514780134904430592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))) = N3.frac (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923) (26119066662604262657717689894632861859597006166726727322260176578386984904583894719150883371540927121752399341794569753575540708774797629823261046981132296388608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26119066662604262657717689894632861859597006166726727322260176578386984904583894719150883371540927121752399341794569753575540708774797629823261046981132296388608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923 : Int) * (13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 : Int) = (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923 : Int) * 1 * 26119066662604262657717689894632861859597006166726727322260176578386984904583894719150883371540927121752399341794569753575540708774797629823261046981132296388608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2)))) = N3.frac (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923) (13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G022082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G022082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G022082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543538421287 : Int) * 1099511627776 - (1087076842573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G022082P06LogUp - q11EdgeS000G022082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087076842573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087076842573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087076842573 : Int) = (1 : Int) * 1099511627776 * (1087076842573 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082P06LogUp - q11EdgeS000G022082P06LogDown) / q11EdgeS000G022082P06LogDown) = N3.frac (1) (1087076842573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23922371615967204999825685522093564126635221840049086836640222055042267721057688061714205863112775822599218312436561979586513782204610312 : Int) * 13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 - (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923 : Int) * 2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365) * (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) = (-57186602961951759173277826130266660191772790256103029700074048176390441380286187462010732190795158092142690218387764948409885059974956864072711750667993279312707 : Int) * 2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 * 13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) = N3.frac (-57186602961951759173277826130266660191772790256103029700074048176390441380286187462010732190795158092142690218387764948409885059974956864072711750667993279312707) (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-57186602961951759173277826130266660191772790256103029700074048176390441380286187462010732190795158092142690218387764948409885059974956864072711750667993279312707 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040) * (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 : Int) = (326910228693582410785449875372817469878582735903231295311833716148278849603224552460303075684105197310987425565776599803713001583664357452464532827546260849705104492344464322093 : Int) * 5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) + ((q11EdgeS000G022082P06LogK : Rat) * L2.lo)) = N3.frac (326910228693582410785449875372817469878582735903231295311833716148278849603224552460303075684105197310987425565776599803713001583664357452464532827546260849705104492344464322093) (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23922371615967204999825685522093564126635221840049086836640222055042267721057688061714205863112775822599218312436561979586513782204610312 : Int) * 13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 + (169940832079630203639015408005329008512078563880662592376684311731209360614655665768071846483771031312915815485286192748986245385923 : Int) * 2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365) * (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) = (-57186602961951759173277825999412219490457533454061165535970711622089947192175991331963812157763950418857827576972443155906190949029778940402343333948584332151997 : Int) * 2103285951970191893479543250163339966116170355183752392074698349754631537674052552950861931494616607924116605567178383453526027452574869365 * 13059533331302131328858844947316430929798503083363363661130088289193492452291947359575441685770463560876199670897284876787770354387398814911630523490566148194304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) = N3.frac (-57186602961951759173277825999412219490457533454061165535970711622089947192175991331963812157763950418857827576972443155906190949029778940402343333948584332151997) (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087076842573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-57186602961951759173277825999412219490457533454061165535970711622089947192175991331963812157763950418857827576972443155906190949029778940402343333948584332151997 : Int) * 1087076842573 + (1 : Int) * 5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040) * (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) = (-57186602957326584451819547113350675091369358446010631232083904277694376503530199547597605374936809149978072962653065097358190852809085526620016419432540921187517 : Int) * 5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 * 1087076842573 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) + ((q11EdgeS000G022082P06LogUp - q11EdgeS000G022082P06LogDown) / q11EdgeS000G022082P06LogDown)) = N3.frac (-57186602957326584451819547113350675091369358446010631232083904277694376503530199547597605374936809149978072962653065097358190852809085526620016419432540921187517) (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-57186602957326584451819547113350675091369358446010631232083904277694376503530199547597605374936809149978072962653065097358190852809085526620016419432540921187517 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040) * (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 : Int) = (326910228694023501820003994420885259496313266366908627653596503736950625410251517783346195249114385836721484165702244518258159119261331445290611902184112650801655219382263009747 : Int) * 5027920332551320561610655304716825907972423687094895009535083991339494594132399733436545049021628470937336873295454677563291586439148543740977751543867967054807040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) + ((q11EdgeS000G022082P06LogUp - q11EdgeS000G022082P06LogDown) / q11EdgeS000G022082P06LogDown)) + ((q11EdgeS000G022082P06LogK : Rat) * L2.hi)) = N3.frac (326910228694023501820003994420885259496313266366908627653596503736950625410251517783346195249114385836721484165702244518258159119261331445290611902184112650801655219382263009747) (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749617750099 : Int) * 479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 ≤ (326910228693582410785449875372817469878582735903231295311833716148278849603224552460303075684105197310987425565776599803713001583664357452464532827546260849705104492344464322093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343125068937257870384874167600014053509069484556899880258113920244766472715490074050517027936879162771455807206634314267187476141491831712875619614938783457832097287230789255168 rfl
  have hInt115 : (326910228693582410785449875372817469878582735903231295311833716148278849603224552460303075684105197310987425565776599803713001583664357452464532827546260849705104492344464322093 : Int) * 1099511627776 < ((749617750099 : Int)+1) * 479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136374779671838710274100985819177870392719578619722034561134659861920557517168286758479654136869279967776911575357136763857635175107875293672093812020060446167902712769210744831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) + ((q11EdgeS000G022082P06LogK : Rat) * L2.lo))) = N3.frac (749617750099) 1099511627776 := root129_rdn_cert (749617750099 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749617750101 : Int)-1) * 479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 < (326910228694023501820003994420885259496313266366908627653596503736950625410251517783346195249114385836721484165702244518258159119261331445290611902184112650801655219382263009747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348609941728160586632601964366030470657100147305210492322699495510834143947477788001766274189847156519440261080439888658723903577032474525084137715501811178118387029476923932671 rfl
  have hInt119 : (326910228694023501820003994420885259496313266366908627653596503736950625410251517783346195249114385836721484165702244518258159119261331445290611902184112650801655219382263009747 : Int) * 1099511627776 ≤ (749617750101 : Int) * 479499848609096580658975153419191923901789063176621914819248580106687030232658360808996682073748442739232718781991451031045111316599707006547713426958843904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130889906880935994026373189053161453244688915871411422496549084595852886285180572807230407883901286219792457701551562372321207739567232481463575711457032725881612970523076067328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) + ((q11EdgeS000G022082P06LogUp - q11EdgeS000G022082P06LogDown) / q11EdgeS000G022082P06LogDown)) + ((q11EdgeS000G022082P06LogK : Rat) * L2.hi))) = N3.frac (749617750101) 1099511627776 := root129_rup_cert (749617750101 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082P06LogPositive.lo = N3.frac (749617750099) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G022082P06LogPositive.hi = N3.frac (749617750101) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749617750099 : Int) * 1099511627776 = (749617750099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) + ((q11EdgeS000G022082P06LogK : Rat) * L2.lo))) = q11EdgeS000G022082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749617750101 : Int) * 1099511627776 = (749617750101 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082P06LogY * q11EdgeS000G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P06LogY) * q11EdgeS000G022082P06LogP6) / ((1 : Rat) - (q11EdgeS000G022082P06LogY ^ 2))))) + ((q11EdgeS000G022082P06LogUp - q11EdgeS000G022082P06LogDown) / q11EdgeS000G022082P06LogDown)) + ((q11EdgeS000G022082P06LogK : Rat) * L2.hi))) = q11EdgeS000G022082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082P06LogValue : QI := ⟨((749617750099 : Rat) / 1099511627776), ((749617750101 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P06LogValue_exact : logI q11EdgeS000G022082P06LogArgument = q11EdgeS000G022082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P06LogArgument q11EdgeS000G022082P06LogK q11EdgeS000G022082P06LogPositive q11EdgeS000G022082P06LogValue q11EdgeS000G022082P06LogK_exact q11EdgeS000G022082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P06LogArgument = N3.frac (49463986245400193312168711028759065261022081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (49463986245400193312168711028759065261022081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49463986245400193312168711028759065261022080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P06LogPositive.lo = N3.frac (749617750099) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G022082P06LogPositive.hi = N3.frac (749617750101) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082P06LogValue.lo = N3.frac (749617750099) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G022082P06LogValue.hi = N3.frac (749617750101) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749617750099 : Int) * 1099511627776 = (749617750099 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G022082P06LogPositive.lo = q11EdgeS000G022082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749617750101 : Int) * 1099511627776 = (749617750101 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082P06LogPositive.hi = q11EdgeS000G022082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P06AtanMagnitude : Rat := ((2343428977502236000747 : Rat) / 65871838550000000000)
def q11EdgeS000G022082P06AtanReduced : Rat := ((65871838550000000000 : Rat) / 2343428977502236000747)
def q11EdgeS000G022082P06AtanRatio : Rat := ((65871838550000000000 : Rat) / 2343428977502236000747)
def q11EdgeS000G022082P06AtanDown : Rat := ((15453178467 : Rat) / 549755813888)
def q11EdgeS000G022082P06AtanUp : Rat := ((30906356935 : Rat) / 1099511627776)
def q11EdgeS000G022082P06AtanIndex : Nat := 0
theorem q11EdgeS000G022082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P06AtanArgument = q11EdgeS000G022082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P06AtanArgument = N3.frac (2343428977502236000747) (65871838550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt5 : (0 : Int) * 65871838550000000000 ≤ (2343428977502236000747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343428977502236000747 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P06AtanMagnitude = N3.frac (2343428977502236000747) (65871838550000000000) := rfl
  have hInt8 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343428977502236000747 : Int) * 65871838550000000000 = (2343428977502236000747 : Int) * 65871838550000000000 := rfl
  have hBridge11 : q11EdgeS000G022082P06AtanArgument = q11EdgeS000G022082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P06AtanMagnitude = q11EdgeS000G022082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P06AtanMagnitude = N3.frac (2343428977502236000747) (65871838550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt5 : (1 : Int) * 65871838550000000000 < (2343428977502236000747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277557138952236000746 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65871838550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65871838550000000000 * (2343428977502236000747 : Int) = (65871838550000000000 : Int) * 1 * (2343428977502236000747 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P06AtanMagnitude) = N3.frac (65871838550000000000) (2343428977502236000747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P06AtanReduced = N3.frac (65871838550000000000) (2343428977502236000747) := rfl
  have hInt14 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65871838550000000000 : Int) * 2343428977502236000747 = (65871838550000000000 : Int) * 2343428977502236000747 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P06AtanMagnitude) = q11EdgeS000G022082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P06AtanIndex_exact : atIdx q11EdgeS000G022082P06AtanReduced = q11EdgeS000G022082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P06AtanReduced = N3.frac (65871838550000000000) (2343428977502236000747) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2343428977502236000747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343428977502236000746 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65871838550000000000 : Int) * 8 < (1 : Int) * 2343428977502236000747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1816454269102236000746 rfl
  have hBridge13 : q11EdgeS000G022082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P06AtanIndex]
theorem q11EdgeS000G022082P06AtanRatio_exact : (q11EdgeS000G022082P06AtanReduced - (q11EdgeS000G022082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P06AtanReduced * ((q11EdgeS000G022082P06AtanIndex : Rat) / 4)) = q11EdgeS000G022082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P06AtanReduced = N3.frac (65871838550000000000) (2343428977502236000747) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65871838550000000000 : Int) * 1 - (0 : Int) * 2343428977502236000747) * (2343428977502236000747 : Int) = (65871838550000000000 : Int) * 2343428977502236000747 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P06AtanReduced - ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (65871838550000000000) (2343428977502236000747) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65871838550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2343428977502236000747 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P06AtanReduced * ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P06AtanReduced * ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65871838550000000000 : Int) * 1 * (2343428977502236000747 : Int) = (65871838550000000000 : Int) * 2343428977502236000747 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P06AtanReduced - ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P06AtanReduced * ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65871838550000000000) (2343428977502236000747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P06AtanRatio = N3.frac (65871838550000000000) (2343428977502236000747) := rfl
  have hInt35 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2343428977502236000747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65871838550000000000 : Int) * 2343428977502236000747 = (65871838550000000000 : Int) * 2343428977502236000747 := rfl
  have hBridge38 : ((q11EdgeS000G022082P06AtanReduced - ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P06AtanReduced * ((q11EdgeS000G022082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P06AtanDown_exact : rdn q11EdgeS000G022082P06AtanRatio = q11EdgeS000G022082P06AtanDown := by
  have hBridge1 : q11EdgeS000G022082P06AtanRatio = N3.frac (65871838550000000000) (2343428977502236000747) := rfl
  have hInt2 : 0 < (2343428977502236000747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30906356934 : Int) * 2343428977502236000747 ≤ (65871838550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545605942608527370302 rfl
  have hInt4 : (65871838550000000000 : Int) * 1099511627776 < ((30906356934 : Int)+1) * 2343428977502236000747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1797823034893708630444 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P06AtanRatio) = N3.frac (30906356934) 1099511627776 := root129_rdn_cert (30906356934 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30906356934 : Int) * 549755813888 = (15453178467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P06AtanRatio) = q11EdgeS000G022082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P06AtanUp_exact : rup q11EdgeS000G022082P06AtanRatio = q11EdgeS000G022082P06AtanUp := by
  have hBridge1 : q11EdgeS000G022082P06AtanRatio = N3.frac (65871838550000000000) (2343428977502236000747) := rfl
  have hInt2 : 0 < (2343428977502236000747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30906356935 : Int)-1) * 2343428977502236000747 < (65871838550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545605942608527370301 rfl
  have hInt4 : (65871838550000000000 : Int) * 1099511627776 ≤ (30906356935 : Int) * 2343428977502236000747 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1797823034893708630445 rfl
  have hBridge5 : (rup q11EdgeS000G022082P06AtanRatio) = N3.frac (30906356935) 1099511627776 := root129_rup_cert (30906356935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P06AtanUp = N3.frac (30906356935) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30906356935 : Int) * 1099511627776 = (30906356935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P06AtanRatio) = q11EdgeS000G022082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P06AtanH0 : Rat := ((970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G022082P06AtanH1 : Rat := ((3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G022082P06AtanH2 : Rat := ((2124538897811746558139584864035601233255933753942533481288077095839951893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G022082P06AtanH3 : Rat := ((1004165293960382823119409494047860821980190330295 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G022082P06AtanH4 : Rat := ((3322396797417633658211183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G022082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P06AtanP1 : Rat := ((238800724732952470089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G022082P06AtanP2 : Rat := ((57025786132983337566902412281566439667921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G022082P06AtanP3 : Rat := ((13617799057022772095849875194524988020988626491572089845314969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G022082P06AtanP4 : Rat := ((3251940284084754716996443361737477465052870540969744516027447798172996452756462241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G022082P06AtanP5 : Rat := ((776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G022082P06AtanP6 : Rat := ((185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G022082P06AtanH6_exact : hsum (-q11EdgeS000G022082P06AtanDown ^ 2) 6 0 = q11EdgeS000G022082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge8 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (-238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P06AtanH5_exact : hsum (-q11EdgeS000G022082P06AtanDown ^ 2) 5 1 = q11EdgeS000G022082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge8 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (-238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-238800724732952470089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH6)) = q11EdgeS000G022082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P06AtanDown ^ 2) 5 0 q11EdgeS000G022082P06AtanH6 q11EdgeS000G022082P06AtanH5 q11EdgeS000G022082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98848bb09846db5b : q11EdgeS000G022082P06AtanH4 = N3.frac (3322396797417633658211183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanH4_exact : hsum (-q11EdgeS000G022082P06AtanDown ^ 2) 4 2 = q11EdgeS000G022082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge8 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (-238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P06AtanH4 = N3.frac (3322396797417633658211183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98848bb09846db5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238800724732952470089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-238800724732952470089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH5) = N3.frac (-238800724732952470089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-238800724732952470089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322396797417633658211183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH5)) = N3.frac (3322396797417633658211183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322396797417633658211183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322396797417633658211183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH5)) = q11EdgeS000G022082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P06AtanDown ^ 2) 4 1 q11EdgeS000G022082P06AtanH5 q11EdgeS000G022082P06AtanH4 q11EdgeS000G022082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f715a86af9a874b : q11EdgeS000G022082P06AtanH3 = N3.frac (1004165293960382823119409494047860821980190330295) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanH3_exact : hsum (-q11EdgeS000G022082P06AtanDown ^ 2) 3 3 = q11EdgeS000G022082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge8 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (-238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P06AtanH3 = N3.frac (1004165293960382823119409494047860821980190330295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3f715a86af9a874b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P06AtanH4 = N3.frac (3322396797417633658211183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98848bb09846db5b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238800724732952470089 : Int) * (3322396797417633658211183 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-88154529230419020803404063511964861894756143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH4) = N3.frac (-88154529230419020803404063511964861894756143) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-88154529230419020803404063511964861894756143 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004165293960382823119409494047860821980190330295 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH4)) = N3.frac (1004165293960382823119409494047860821980190330295) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004165293960382823119409494047860821980190330295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004165293960382823119409494047860821980190330295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH4)) = q11EdgeS000G022082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P06AtanDown ^ 2) 3 2 q11EdgeS000G022082P06AtanH4 q11EdgeS000G022082P06AtanH3 q11EdgeS000G022082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec6d54099c5f97dd : q11EdgeS000G022082P06AtanH2 = N3.frac (2124538897811746558139584864035601233255933753942533481288077095839951893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanH2_exact : hsum (-q11EdgeS000G022082P06AtanDown ^ 2) 2 4 = q11EdgeS000G022082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge8 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (-238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P06AtanH2 = N3.frac (2124538897811746558139584864035601233255933753942533481288077095839951893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec6d54099c5f97dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P06AtanH3 = N3.frac (1004165293960382823119409494047860821980190330295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3f715a86af9a874b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-238800724732952470089 : Int) * (1004165293960382823119409494047860821980190330295 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-239795399949417678063988309144521219801561897189115540396073018046255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH3) = N3.frac (-239795399949417678063988309144521219801561897189115540396073018046255) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-239795399949417678063988309144521219801561897189115540396073018046255 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124538897811746558139584864035601233255933753942533481288077095839951893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH3)) = N3.frac (2124538897811746558139584864035601233255933753942533481288077095839951893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124538897811746558139584864035601233255933753942533481288077095839951893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124538897811746558139584864035601233255933753942533481288077095839951893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH3)) = q11EdgeS000G022082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P06AtanDown ^ 2) 2 3 q11EdgeS000G022082P06AtanH3 q11EdgeS000G022082P06AtanH2 q11EdgeS000G022082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b13269059d043572 : q11EdgeS000G022082P06AtanH1 = N3.frac (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanH1_exact : hsum (-q11EdgeS000G022082P06AtanDown ^ 2) 1 5 = q11EdgeS000G022082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge8 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (-238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P06AtanH1 = N3.frac (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b13269059d043572
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P06AtanH2 = N3.frac (2124538897811746558139584864035601233255933753942533481288077095839951893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec6d54099c5f97dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-238800724732952470089 : Int) * (2124538897811746558139584864035601233255933753942533481288077095839951893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-507341428520793126739522155298795910820741002486666146594163520323078268954528858185281428477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH2) = N3.frac (-507341428520793126739522155298795910820741002486666146594163520323078268954528858185281428477) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-507341428520793126739522155298795910820741002486666146594163520323078268954528858185281428477 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH2)) = N3.frac (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH2)) = q11EdgeS000G022082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P06AtanDown ^ 2) 1 4 q11EdgeS000G022082P06AtanH2 q11EdgeS000G022082P06AtanH1 q11EdgeS000G022082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91a452f55ef80d8e : q11EdgeS000G022082P06AtanH0 = N3.frac (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanH0_exact : hsum (-q11EdgeS000G022082P06AtanDown ^ 2) 0 6 = q11EdgeS000G022082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge8 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (-238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P06AtanH0 = N3.frac (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91a452f55ef80d8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P06AtanH1 = N3.frac (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b13269059d043572
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-238800724732952470089 : Int) * (3210802228954868799221669546328156597119261375067974831363385552452915899667927865608414481771529 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-255580633082867285752961109148118477204395442913343795172879069981190986991944371806417834229695651674785681701432027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH1) = N3.frac (-255580633082867285752961109148118477204395442913343795172879069981190986991944371806417834229695651674785681701432027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-255580633082867285752961109148118477204395442913343795172879069981190986991944371806417834229695651674785681701432027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH1)) = N3.frac (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P06AtanDown ^ 2)) * q11EdgeS000G022082P06AtanH1)) = q11EdgeS000G022082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P06AtanDown ^ 2) 0 5 q11EdgeS000G022082P06AtanH1 q11EdgeS000G022082P06AtanH0 q11EdgeS000G022082P06AtanH1_exact hBridge33
theorem q11EdgeS000G022082P06AtanP0_exact : (q11EdgeS000G022082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4323c4bd119c92ec : q11EdgeS000G022082P06AtanP1 = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanP1_exact : (q11EdgeS000G022082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P06AtanP1 = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4323c4bd119c92ec
  have hBridge2 : q11EdgeS000G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge10 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (238800724732952470089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06AtanP0 * (q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238800724732952470089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (238800724732952470089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P06AtanP0 * (q11EdgeS000G022082P06AtanDown ^ 2)) = q11EdgeS000G022082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06AtanDown ^ 2) 0 q11EdgeS000G022082P06AtanP0 q11EdgeS000G022082P06AtanP1 q11EdgeS000G022082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fab56aa9783fe60e : q11EdgeS000G022082P06AtanP2 = N3.frac (57025786132983337566902412281566439667921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanP2_exact : (q11EdgeS000G022082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P06AtanP2 = N3.frac (57025786132983337566902412281566439667921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fab56aa9783fe60e
  have hBridge2 : q11EdgeS000G022082P06AtanP1 = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4323c4bd119c92ec
  have hBridge3 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge10 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238800724732952470089 : Int) * (238800724732952470089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (57025786132983337566902412281566439667921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06AtanP1 * (q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (57025786132983337566902412281566439667921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57025786132983337566902412281566439667921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (57025786132983337566902412281566439667921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P06AtanP1 * (q11EdgeS000G022082P06AtanDown ^ 2)) = q11EdgeS000G022082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06AtanDown ^ 2) 1 q11EdgeS000G022082P06AtanP1 q11EdgeS000G022082P06AtanP2 q11EdgeS000G022082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95baee3ff295043c : q11EdgeS000G022082P06AtanP3 = N3.frac (13617799057022772095849875194524988020988626491572089845314969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanP3_exact : (q11EdgeS000G022082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P06AtanP3 = N3.frac (13617799057022772095849875194524988020988626491572089845314969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_95baee3ff295043c
  have hBridge2 : q11EdgeS000G022082P06AtanP2 = N3.frac (57025786132983337566902412281566439667921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fab56aa9783fe60e
  have hBridge3 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge10 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57025786132983337566902412281566439667921 : Int) * (238800724732952470089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13617799057022772095849875194524988020988626491572089845314969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06AtanP2 * (q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (13617799057022772095849875194524988020988626491572089845314969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13617799057022772095849875194524988020988626491572089845314969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13617799057022772095849875194524988020988626491572089845314969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P06AtanP2 * (q11EdgeS000G022082P06AtanDown ^ 2)) = q11EdgeS000G022082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06AtanDown ^ 2) 2 q11EdgeS000G022082P06AtanP2 q11EdgeS000G022082P06AtanP3 q11EdgeS000G022082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4ac3ea90b571aa4 : q11EdgeS000G022082P06AtanP4 = N3.frac (3251940284084754716996443361737477465052870540969744516027447798172996452756462241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanP4_exact : (q11EdgeS000G022082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P06AtanP4 = N3.frac (3251940284084754716996443361737477465052870540969744516027447798172996452756462241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4ac3ea90b571aa4
  have hBridge2 : q11EdgeS000G022082P06AtanP3 = N3.frac (13617799057022772095849875194524988020988626491572089845314969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_95baee3ff295043c
  have hBridge3 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge10 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13617799057022772095849875194524988020988626491572089845314969 : Int) * (238800724732952470089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3251940284084754716996443361737477465052870540969744516027447798172996452756462241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06AtanP3 * (q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (3251940284084754716996443361737477465052870540969744516027447798172996452756462241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3251940284084754716996443361737477465052870540969744516027447798172996452756462241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3251940284084754716996443361737477465052870540969744516027447798172996452756462241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P06AtanP3 * (q11EdgeS000G022082P06AtanDown ^ 2)) = q11EdgeS000G022082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06AtanDown ^ 2) 3 q11EdgeS000G022082P06AtanP3 q11EdgeS000G022082P06AtanP4 q11EdgeS000G022082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47637e8c92dcdd43 : q11EdgeS000G022082P06AtanP5 = N3.frac (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanP5_exact : (q11EdgeS000G022082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P06AtanP5 = N3.frac (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47637e8c92dcdd43
  have hBridge2 : q11EdgeS000G022082P06AtanP4 = N3.frac (3251940284084754716996443361737477465052870540969744516027447798172996452756462241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4ac3ea90b571aa4
  have hBridge3 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge10 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3251940284084754716996443361737477465052870540969744516027447798172996452756462241 : Int) * (238800724732952470089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06AtanP4 * (q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P06AtanP4 * (q11EdgeS000G022082P06AtanDown ^ 2)) = q11EdgeS000G022082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06AtanDown ^ 2) 4 q11EdgeS000G022082P06AtanP4 q11EdgeS000G022082P06AtanP5 q11EdgeS000G022082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e1d9d246809ff783 : q11EdgeS000G022082P06AtanP6 = N3.frac (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanP6_exact : (q11EdgeS000G022082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P06AtanP6 = N3.frac (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e1d9d246809ff783
  have hBridge2 : q11EdgeS000G022082P06AtanP5 = N3.frac (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47637e8c92dcdd43
  have hBridge3 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453178467 : Int) * (15453178467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238800724732952470089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P06AtanDown ^ 2) = (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanDown) := pow_two q11EdgeS000G022082P06AtanDown
  have hBridge10 : (q11EdgeS000G022082P06AtanDown ^ 2) = N3.frac (238800724732952470089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776565696627722767583011124658140829601581242236322290506100054513497143561077070215946476298010409449 : Int) * (238800724732952470089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P06AtanP5 * (q11EdgeS000G022082P06AtanDown ^ 2)) = N3.frac (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P06AtanP5 * (q11EdgeS000G022082P06AtanDown ^ 2)) = q11EdgeS000G022082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P06AtanDown ^ 2) 5 q11EdgeS000G022082P06AtanP5 q11EdgeS000G022082P06AtanP6 q11EdgeS000G022082P06AtanP5_exact hBridge19
def q11EdgeS000G022082P06AtanSeries : QI := ⟨((58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Rat) / (5005 * 2 ^ 507)), ((58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G022082P06AtanShifted : QI := ⟨((58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Rat) / (5005 * 2 ^ 507)), ((58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G022082P06AtanPositive : QI := ⟨((61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969 : Rat) / (95462799072265625 * 2 ^ 507)), ((61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G022082P06AtanValue : QI := ⟨((212026325669 : Rat) / 137438953472), ((848105302677 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_56b3f62451f555d7 : q11EdgeS000G022082P06AtanSeries.lo = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d10dd1ec70b0d917 : q11EdgeS000G022082P06AtanSeries.hi = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanSeries_exact : atser q11EdgeS000G022082P06AtanRatio = q11EdgeS000G022082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P06AtanRatio q11EdgeS000G022082P06AtanDown q11EdgeS000G022082P06AtanUp q11EdgeS000G022082P06AtanH0 q11EdgeS000G022082P06AtanP6 q11EdgeS000G022082P06AtanSeries
    q11EdgeS000G022082P06AtanDown_exact q11EdgeS000G022082P06AtanUp_exact q11EdgeS000G022082P06AtanH0_exact q11EdgeS000G022082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P06AtanDown = N3.frac (15453178467) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082P06AtanUp = N3.frac (30906356935) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P06AtanH0 = N3.frac (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91a452f55ef80d8e
  have hBridge7 : q11EdgeS000G022082P06AtanP6 = N3.frac (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e1d9d246809ff783
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15453178467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15453178467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15453178467 : Int) * (970609852046077100504802586958390525679960380181355262103073070410633393462699325093441102686134625737800527999458514213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (14999007265496494541342610166871295496414374280431652691208349906197174803688923778229396810962111457914483107222462899496145051471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanH0) = N3.frac (14999007265496494541342610166871295496414374280431652691208349906197174803688923778229396810962111457914483107222462899496145051471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15453178467 : Int) * (185444451157450300899781206643489542773368448949755763307516496535798854532162427150104135137290987975600063157878815470961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2865706199450944216487169667514449948125092776367554526452862623514286953499677778182445397911243184097698817395172932631320988996787 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanP6) = N3.frac (2865706199450944216487169667514449948125092776367554526452862623514286953499677778182445397911243184097698817395172932631320988996787) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2865706199450944216487169667514449948125092776367554526452862623514286953499677778182445397911243184097698817395172932631320988996787 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2865706199450944216487169667514449948125092776367554526452862623514286953499677778182445397911243184097698817395172932631320988996787 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanP6) / (13 : Rat)) = N3.frac (2865706199450944216487169667514449948125092776367554526452862623514286953499677778182445397911243184097698817395172932631320988996787) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((14999007265496494541342610166871295496414374280431652691208349906197174803688923778229396810962111457914483107222462899496145051471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2865706199450944216487169667514449948125092776367554526452862623514286953499677778182445397911243184097698817395172932631320988996787 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanH0) - ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanP6) / (13 : Rat))) = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((14999007265496494541342610166871295496414374280431652691208349906197174803688923778229396810962111457914483107222462899496145051471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2865706199450944216487169667514449948125092776367554526452862623514286953499677778182445397911243184097698817395172932631320988996787 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58931233243499914577686797349752640212086890216141690371666160120321180639801698295254583522223290997321128183286373388914982480586257507221601894933913907 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanH0) + ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanP6) / (13 : Rat))) = N3.frac (58931233243499914577686797349752640212086890216141690371666160120321180639801698295254583522223290997321128183286373388914982480586257507221601894933913907) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30906356935 : Int) * 549755813888 - (15453178467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G022082P06AtanUp - q11EdgeS000G022082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((58931233243499914577686797349752640212086890216141690371666160120321180639801698295254583522223290997321128183286373388914982480586257507221601894933913907 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanH0) + ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P06AtanUp - q11EdgeS000G022082P06AtanDown)) = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P06AtanSeries.lo = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56b3f62451f555d7
  have hBridge52 : q11EdgeS000G022082P06AtanSeries.hi = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d10dd1ec70b0d917
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanH0) - ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanP6) / (13 : Rat))) = q11EdgeS000G022082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanH0) + ((q11EdgeS000G022082P06AtanDown * q11EdgeS000G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P06AtanUp - q11EdgeS000G022082P06AtanDown)) = q11EdgeS000G022082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_be5761045d143c14 : q11EdgeS000G022082P06AtanShifted.lo = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17114c6bdeb22310 : q11EdgeS000G022082P06AtanShifted.hi = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanShifted_exact : atanS q11EdgeS000G022082P06AtanReduced = q11EdgeS000G022082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P06AtanReduced q11EdgeS000G022082P06AtanRatio q11EdgeS000G022082P06AtanIndex q11EdgeS000G022082P06AtanSeries q11EdgeS000G022082P06AtanShifted
    q11EdgeS000G022082P06AtanIndex_exact q11EdgeS000G022082P06AtanRatio_exact q11EdgeS000G022082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P06AtanSeries.lo = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56b3f62451f555d7
  have hBridge5 : q11EdgeS000G022082P06AtanSeries.hi = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d10dd1ec70b0d917
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P06AtanSeries.lo) = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P06AtanSeries.hi) = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P06AtanShifted.lo = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be5761045d143c14
  have hBridge17 : q11EdgeS000G022082P06AtanShifted.hi = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17114c6bdeb22310
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P06AtanSeries.lo) = q11EdgeS000G022082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P06AtanSeries.hi) = q11EdgeS000G022082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_20eec68066d163a4 : q11EdgeS000G022082P06AtanPositive.lo = N3.frac (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89d04ec21136f698 : q11EdgeS000G022082P06AtanPositive.hi = N3.frac (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P06AtanPositive_exact : atanP q11EdgeS000G022082P06AtanMagnitude = q11EdgeS000G022082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P06AtanMagnitude q11EdgeS000G022082P06AtanReduced q11EdgeS000G022082P06AtanShifted q11EdgeS000G022082P06AtanPositive
    q11EdgeS000G022082P06AtanReduced_exact q11EdgeS000G022082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P06AtanMagnitude = N3.frac (2343428977502236000747) (65871838550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt7 : (1 : Int) * 65871838550000000000 < (2343428977502236000747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277557138952236000746 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P06AtanShifted.lo = N3.frac (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be5761045d143c14
  have hBridge24 : q11EdgeS000G022082P06AtanShifted.hi = N3.frac (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17114c6bdeb22310
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (58931233245407184047209690552641421234439770753284235989834883339321434617209533445742001360199625475572199632951282298859152420477824538261010814362378547 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P06AtanShifted.hi) = N3.frac (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (58931233243499914575480203576175413165391769572155563911609838682518163654432994075148582568028539108120645226894716137159754391191974349095484733406387917 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P06AtanShifted.lo) = N3.frac (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P06AtanPositive.lo = N3.frac (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20eec68066d163a4
  have hBridge46 : q11EdgeS000G022082P06AtanPositive.hi = N3.frac (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89d04ec21136f698
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P06AtanShifted.hi) = q11EdgeS000G022082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P06AtanShifted.lo) = q11EdgeS000G022082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P06AtanValue_exact : atanI q11EdgeS000G022082P06AtanArgument = q11EdgeS000G022082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P06AtanArgument q11EdgeS000G022082P06AtanMagnitude q11EdgeS000G022082P06AtanPositive q11EdgeS000G022082P06AtanValue
    q11EdgeS000G022082P06AtanMagnitude_exact q11EdgeS000G022082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P06AtanArgument = N3.frac (2343428977502236000747) (65871838550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65871838550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65871838549999999999 rfl
  have hInt7 : (0 : Int) * 65871838550000000000 ≤ (2343428977502236000747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343428977502236000747 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P06AtanPositive.lo = N3.frac (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20eec68066d163a4
  have hBridge10 : q11EdgeS000G022082P06AtanPositive.hi = N3.frac (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89d04ec21136f698
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696210605352 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3355595338320384163541226565868786587422212873967947518018646877140838010265530445736400130198694085734994934371966711784639121386484815305706769331891749133473697234944 rfl
  have hInt13 : (61705221204165927916506688072827524044799202950908465640148263355015769631706942058833095976117577405765949971052149497467382269974086891336957572944144612589223008170969 : Int) * 1099511627776 < ((1696210605352 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36642744487168361098704902420025094654873425408369794843709559415147125004884362491741057907133215842341635568700392066050156701397100126666727997720908250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P06AtanPositive.lo) = N3.frac (1696210605352) 1099511627776 := root129_rdn_cert (1696210605352 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696210605354 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3355595604489208267295205510476689471365331189142845211523732519863779460934250827244441931194236825029475127734523139570551102336604910230372153741063023354471207927807 rfl
  have hInt17 : (61705221204202306194899762332999012419644216577350551625000203366205963114991881219769050157193904537068853054201008566488323398817074917166697158765749736510205787474983 : Int) * 1099511627776 ≤ (1696210605354 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36642744220999536994950923475417191770930307093194897150204473772424183554215642110233016106137673103047155375337835638264244720446980031742062613311736976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G022082P06AtanPositive.hi) = N3.frac (1696210605354) 1099511627776 := root129_rup_cert (1696210605354 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P06AtanValue.lo = N3.frac (212026325669) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G022082P06AtanValue.hi = N3.frac (848105302677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696210605352 : Int) * 137438953472 = (212026325669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P06AtanPositive.lo) = q11EdgeS000G022082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696210605354 : Int) * 549755813888 = (848105302677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P06AtanPositive.hi) = q11EdgeS000G022082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P06 : EV := ⟨⟨((-475825340391 : Rat) / 549755813888), ((-237912670195 : Rat) / 274877906944)⟩, ⟨((749617750099 : Rat) / 2199023255552), ((749617750101 : Rat) / 2199023255552)⟩, ⟨((212026325669 : Rat) / 137438953472), ((848105302677 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G022082P06AtU_exact : edge q11EdgeS000G022082P06U q11EdgeS000G022082Y = q11EdgeS000G022082P06 := by
  refine q11Edge082_exact q11EdgeS000G022082P06U q11EdgeS000G022082Y q11EdgeS000G022082P06LogArgument q11EdgeS000G022082P06AtanArgument q11EdgeS000G022082P06LogValue q11EdgeS000G022082P06AtanValue q11EdgeS000G022082P06
    q11EdgeS000G022082P06LogArgument_exact q11EdgeS000G022082P06AtanArgument_exact q11EdgeS000G022082P06LogValue_exact q11EdgeS000G022082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P06U = N3.frac (7030286932506708002241) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (7030286932506708002241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7030286932506708002241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P06LogValue.lo = N3.frac (749617750099) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G022082P06LogValue.hi = N3.frac (749617750101) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749617750099 : Int) * (2199023255552 : Int) = (749617750099 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.lo) = N3.frac (749617750099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749617750101 : Int) * (2199023255552 : Int) = (749617750101 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.hi) = N3.frac (749617750101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P06AtanValue.lo = N3.frac (212026325669) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G022082P06AtanValue.hi = N3.frac (848105302677) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749617750099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449405505453 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449405505453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7030286932506708002241 : Int) * (-1449405505453 : Int) * (10998391425783021450907447459840000 : Int) = (-10189736584889506008301196461720173 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189736584889506008301196461720173) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074061662674123188565180416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (212026325669 : Int) * (1074061662674123188565180416 : Int) = (65468268247584790968515625 : Int) * 1000297872977446009 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.lo) = N3.frac (65468268247584790968515625) (1074061662674123188565180416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074061662674123188565180416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189736584889506008301196461720173 : Int) * 1074061662674123188565180416 + (65468268247584790968515625 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (-9519341518034237748783596461720173 : Int) * 10998391425783021450907447459840000 * 1074061662674123188565180416 := rfl
  have hBridge57 : ((q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.lo)) = N3.frac (-9519341518034237748783596461720173) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749617750101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449405505451 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449405505451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7030286932506708002241 : Int) * (-1449405505451 : Int) * (10998391425783021450907447459840000 : Int) = (-10189736584875445434436183045715691 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189736584875445434436183045715691) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (848105302677 : Int) * (4296246650696492754260721664 : Int) = (261873072990647938117265625 : Int) * 1000297872977446009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.hi) = N3.frac (261873072990647938117265625) (4296246650696492754260721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189736584875445434436183045715691 : Int) * 4296246650696492754260721664 + (261873072990647938117265625 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (-9519341518019386712855983045715691 : Int) * 10998391425783021450907447459840000 * 4296246650696492754260721664 := rfl
  have hBridge77 : ((q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.hi)) = N3.frac (-9519341518019386712855983045715691) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-951650680782 : Int) * 10998391425783021450907447459840000 ≤ (-9519341518034237748783596461720173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840384308543857237171116548554752 rfl
  have hInt80 : (-9519341518034237748783596461720173 : Int) * 1099511627776 < ((-951650680782 : Int)+1) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7158007117239164213736330911285247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.lo))) = N3.frac (-951650680782) 1099511627776 := root129_rdn_cert (-951650680782 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-951650680780 : Int)-1) * 10998391425783021450907447459840000 < (-9519341518019386712855983045715691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9170879569690920924207523020406783 rfl
  have hInt84 : (-9519341518019386712855983045715691 : Int) * 1099511627776 ≤ (-951650680780 : Int) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1827511856092100526699924439433216 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.hi))) = N3.frac (-951650680780) 1099511627776 := root129_rup_cert (-951650680780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P06.g.lo = N3.frac (-475825340391) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-951650680782 : Int) * 549755813888 = (-475825340391 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.lo))) = q11EdgeS000G022082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P06.g.hi = N3.frac (-237912670195) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-951650680780 : Int) * 274877906944 = (-237912670195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P06AtanValue.hi))) = q11EdgeS000G022082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P06.l.lo = N3.frac (749617750099) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749617750099 : Int) * 2199023255552 = (749617750099 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.lo) = q11EdgeS000G022082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P06.l.hi = N3.frac (749617750101) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749617750101 : Int) * 2199023255552 = (749617750101 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P06LogValue.hi) = q11EdgeS000G022082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P06.a.lo = N3.frac (212026325669) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212026325669 : Int) * 137438953472 = (212026325669 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G022082P06AtanValue.lo = q11EdgeS000G022082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P06.a.hi = N3.frac (848105302677) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848105302677 : Int) * 549755813888 = (848105302677 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G022082P06AtanValue.hi = q11EdgeS000G022082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P06_exact : edge (q11EdgeS000G022082X - pinnedEdge 6) q11EdgeS000G022082Y = q11EdgeS000G022082P06 := by
  rw [q11EdgeS000G022082P06U_exact]
  exact q11EdgeS000G022082P06AtU_exact

end Li2Lean.P0.Q11Data
end
