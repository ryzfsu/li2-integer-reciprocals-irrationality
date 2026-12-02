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
def q11EdgeS000G022082P08U : Rat := ((5779914591284900490991 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082P08LogArgument : Rat := ((33446464574573713685727558189128912872162081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082P08AtanArgument : Rat := ((825702084469271498713 : Rat) / 28230787950000000000)
theorem q11EdgeS000G022082P08U_exact : q11EdgeS000G022082X - pinnedEdge 8 = q11EdgeS000G022082P08U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (40 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (5779914591284900490991 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 8) = N3.frac (5779914591284900490991) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P08U = N3.frac (5779914591284900490991) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5779914591284900490991 : Int) * 5001489364887230045000 = (5779914591284900490991 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 8) = q11EdgeS000G022082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P08LogArgument_exact : q11EdgeS000G022082P08U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P08LogArgument := by
  have hBridge1 : q11EdgeS000G022082P08U = N3.frac (5779914591284900490991) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5779914591284900490991 : Int) * (5779914591284900490991 : Int) * (25014895867080067763764659912750702025000000 : Int) = (33407412682548098290805058189128912872162081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082P08U * q11EdgeS000G022082P08U) = N3.frac (33407412682548098290805058189128912872162081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08U ^ 2) = (q11EdgeS000G022082P08U * q11EdgeS000G022082P08U) := pow_two q11EdgeS000G022082P08U
  have hBridge8 : (q11EdgeS000G022082P08U ^ 2) = N3.frac (33407412682548098290805058189128912872162081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33407412682548098290805058189128912872162081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (33446464574573713685727558189128912872162081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P08U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (33446464574573713685727558189128912872162081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P08LogArgument = N3.frac (33446464574573713685727558189128912872162081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33446464574573713685727558189128912872162081 : Int) * 25014895867080067763764659912750702025000000 = (33446464574573713685727558189128912872162081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082P08U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P08AtanArgument_exact : q11EdgeS000G022082P08U / q11EdgeS000G022082Y = q11EdgeS000G022082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P08U = N3.frac (5779914591284900490991) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28230787950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5779914591284900490991 : Int) * 1000297872977446009 * (28230787950000000000 : Int) = (825702084469271498713 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P08U / q11EdgeS000G022082Y) = N3.frac (825702084469271498713) (28230787950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P08AtanArgument = N3.frac (825702084469271498713) (28230787950000000000) := rfl
  have hInt10 : (28230787950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28230787950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (825702084469271498713 : Int) * 28230787950000000000 = (825702084469271498713 : Int) * 28230787950000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P08U / q11EdgeS000G022082Y) = q11EdgeS000G022082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P08LogK : Int := 1
def q11EdgeS000G022082P08LogDown : Rat := ((735057561365 : Rat) / 1099511627776)
def q11EdgeS000G022082P08LogUp : Rat := ((367528780683 : Rat) / 549755813888)
def q11EdgeS000G022082P08LogY : Rat := ((-364454066411 : Rat) / 1834569189141)
theorem q11EdgeS000G022082P08LogK_exact : logRed q11EdgeS000G022082P08LogArgument = q11EdgeS000G022082P08LogK := by
  have hBridge1 : q11EdgeS000G022082P08LogArgument = N3.frac (33446464574573713685727558189128912872162081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-555185748931099606862987836264234063987679 : Int) * 33446464574573713685727558189128912872162081 + (742317720713330975474115495067463329293891 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P08LogArgument.num = (33446464574573713685727558189128912872162081 : Int) ∧ q11EdgeS000G022082P08LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (-555185748931099606862987836264234063987679) (742317720713330975474115495067463329293891) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33446464574573713685727558189128912872162081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33446464574573713685727558189128912872162081 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33446464574573713685727558189128912872162081 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33446464574573713685727558189128912872162081 : Int) * 1 * (25014895867080067763764659912750702025000000 : Int) = (33446464574573713685727558189128912872162081 : Int) * 25014895867080067763764659912750702025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P08LogArgument / pow2z (0 : Int)) = N3.frac (33446464574573713685727558189128912872162081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt41 : (4 : Int) * 25014895867080067763764659912750702025000000 < (33446464574573713685727558189128912872162081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279810255400870002124034916383930516486242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G022082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33446464574573713685727558189128912872162081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G022082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G022082P08LogDown_exact : rdn (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK) = q11EdgeS000G022082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogArgument = N3.frac (33446464574573713685727558189128912872162081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50029791734160135527529319825501404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33446464574573713685727558189128912872162081 : Int) * 1 * (50029791734160135527529319825501404050000000 : Int) = (33446464574573713685727558189128912872162081 : Int) * 25014895867080067763764659912750702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK) = N3.frac (33446464574573713685727558189128912872162081) (50029791734160135527529319825501404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50029791734160135527529319825501404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735057561365 : Int) * 50029791734160135527529319825501404050000000 ≤ (33446464574573713685727558189128912872162081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31279688632076348920680460199674548563561856 rfl
  have hInt18 : (33446464574573713685727558189128912872162081 : Int) * 1099511627776 < ((735057561365 : Int)+1) * 50029791734160135527529319825501404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18750103102083786606848859625826855486438143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK)) = N3.frac (735057561365) 1099511627776 := root129_rdn_cert (735057561365 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P08LogDown = N3.frac (735057561365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735057561365 : Int) * 1099511627776 = (735057561365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK)) = q11EdgeS000G022082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P08LogUp_exact : rup (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK) = q11EdgeS000G022082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogArgument = N3.frac (33446464574573713685727558189128912872162081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50029791734160135527529319825501404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33446464574573713685727558189128912872162081 : Int) * 1 * (50029791734160135527529319825501404050000000 : Int) = (33446464574573713685727558189128912872162081 : Int) * 25014895867080067763764659912750702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK) = N3.frac (33446464574573713685727558189128912872162081) (50029791734160135527529319825501404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50029791734160135527529319825501404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735057561366 : Int)-1) * 50029791734160135527529319825501404050000000 < (33446464574573713685727558189128912872162081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31279688632076348920680460199674548563561855 rfl
  have hInt18 : (33446464574573713685727558189128912872162081 : Int) * 1099511627776 ≤ (735057561366 : Int) * 50029791734160135527529319825501404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18750103102083786606848859625826855486438144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK)) = N3.frac (735057561366) 1099511627776 := root129_rup_cert (735057561366 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P08LogUp = N3.frac (367528780683) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735057561366 : Int) * 549755813888 = (367528780683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P08LogArgument / pow2z q11EdgeS000G022082P08LogK)) = q11EdgeS000G022082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P08LogY_exact : logCoordinate q11EdgeS000G022082P08LogDown = q11EdgeS000G022082P08LogY := by
  have hBridge1 : q11EdgeS000G022082P08LogDown = N3.frac (735057561365) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735057561365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364454066411 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P08LogDown - (1 : Rat)) = N3.frac (-364454066411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735057561365 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834569189141 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P08LogDown + (1 : Rat)) = N3.frac (1834569189141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364454066411 : Int) * 1099511627776 * (1834569189141 : Int) = (-364454066411 : Int) * 1099511627776 * (1834569189141 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P08LogDown - (1 : Rat)) / (q11EdgeS000G022082P08LogDown + (1 : Rat))) = N3.frac (-364454066411) (1834569189141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P08LogDown = ((q11EdgeS000G022082P08LogDown - (1 : Rat)) / (q11EdgeS000G022082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P08LogDown = N3.frac (-364454066411) (1834569189141) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt23 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364454066411 : Int) * 1834569189141 = (-364454066411 : Int) * 1834569189141 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P08LogDown = q11EdgeS000G022082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P08LogH0 : Rat := ((18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308 : Rat) / 18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265)
def q11EdgeS000G022082P08LogH1 : Rat := ((1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683 : Rat) / 5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065)
def q11EdgeS000G022082P08LogH2 : Rat := ((335662738706533942160074122465945589032238310555678186681201795448821020768 : Rat) / 1630882950798470550119008558972467937547755931035045477021982401944880544865)
def q11EdgeS000G022082P08LogH3 : Rat := ((14283489382632153391024397655216632653457975137679 : Rat) / 96913571228528344444632453270613907706124121046933)
def q11EdgeS000G022082P08LogH4 : Rat := ((471821309949527789398580 : Rat) / 4113565023022236506166299)
def q11EdgeS000G022082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P08LogP1 : Rat := ((132826766523513598420921 : Rat) / 3365644109745466232317881)
def q11EdgeS000G022082P08LogP2 : Rat := ((17642949905091992744613774074593338544690488241 : Rat) / 11327560273464351948073923109552274926689832330161)
def q11EdgeS000G022082P08LogP3 : Rat := ((2343455987829700520337267289106754588239437469627962554992266118889961 : Rat) / 38124536512172038833950849430525224514103385400819244917396991214295908841)
def q11EdgeS000G022082P08LogP4 : Rat := ((311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081 : Rat) / 128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921)
def q11EdgeS000G022082P08LogP5 : Rat := ((41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601 : Rat) / 431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401)
def q11EdgeS000G022082P08LogP6 : Rat := ((5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521 : Rat) / 1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281)
theorem q11EdgeS000G022082P08LogH6_exact : hsum (q11EdgeS000G022082P08LogY ^ 2) 6 0 = q11EdgeS000G022082P08LogH6 := by
  have hBridge1 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt2 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge6 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge8 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P08LogH5_exact : hsum (q11EdgeS000G022082P08LogY ^ 2) 5 1 = q11EdgeS000G022082P08LogH5 := by
  have hBridge1 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt2 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge6 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge8 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132826766523513598420921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365644109745466232317881 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH6)) = q11EdgeS000G022082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 5 0 q11EdgeS000G022082P08LogH6 q11EdgeS000G022082P08LogH5 q11EdgeS000G022082P08LogH6_exact hBridge32
theorem q11EdgeS000G022082P08LogH4_exact : hsum (q11EdgeS000G022082P08LogY ^ 2) 4 2 = q11EdgeS000G022082P08LogH4 := by
  have hBridge1 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt2 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge6 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge8 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogH4 = N3.frac (471821309949527789398580) (4113565023022236506166299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37022085207200128555496691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132826766523513598420921 : Int) * (1 : Int) * (37022085207200128555496691 : Int) = (132826766523513598420921 : Int) * 3365644109745466232317881 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH5) = N3.frac (132826766523513598420921) (37022085207200128555496691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37022085207200128555496691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4113565023022236506166299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37022085207200128555496691 + (132826766523513598420921 : Int) * 9) * (4113565023022236506166299 : Int) = (471821309949527789398580 : Int) * 9 * 37022085207200128555496691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH5)) = N3.frac (471821309949527789398580) (4113565023022236506166299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4113565023022236506166299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4113565023022236506166299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (471821309949527789398580 : Int) * 4113565023022236506166299 = (471821309949527789398580 : Int) * 4113565023022236506166299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH5)) = q11EdgeS000G022082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 4 1 q11EdgeS000G022082P08LogH5 q11EdgeS000G022082P08LogH4 q11EdgeS000G022082P08LogH5_exact hBridge32
theorem q11EdgeS000G022082P08LogH3_exact : hsum (q11EdgeS000G022082P08LogY ^ 2) 3 3 = q11EdgeS000G022082P08LogH3 := by
  have hBridge1 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt2 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge6 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge8 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogH3 = N3.frac (14283489382632153391024397655216632653457975137679) (96913571228528344444632453270613907706124121046933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P08LogH4 = N3.frac (471821309949527789398580) (4113565023022236506166299) := rfl
  have hInt19 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4113565023022236506166299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13844795889789763492090350467230558243732017292419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132826766523513598420921 : Int) * (471821309949527789398580 : Int) * (13844795889789763492090350467230558243732017292419 : Int) = (62670498977484271276292455426582058532279692180 : Int) * 3365644109745466232317881 * 4113565023022236506166299 := rfl
  have hBridge23 : ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH4) = N3.frac (62670498977484271276292455426582058532279692180) (13844795889789763492090350467230558243732017292419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13844795889789763492090350467230558243732017292419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96913571228528344444632453270613907706124121046933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13844795889789763492090350467230558243732017292419 + (62670498977484271276292455426582058532279692180 : Int) * 7) * (96913571228528344444632453270613907706124121046933 : Int) = (14283489382632153391024397655216632653457975137679 : Int) * 7 * 13844795889789763492090350467230558243732017292419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH4)) = N3.frac (14283489382632153391024397655216632653457975137679) (96913571228528344444632453270613907706124121046933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96913571228528344444632453270613907706124121046933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96913571228528344444632453270613907706124121046933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14283489382632153391024397655216632653457975137679 : Int) * 96913571228528344444632453270613907706124121046933 = (14283489382632153391024397655216632653457975137679 : Int) * 96913571228528344444632453270613907706124121046933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH4)) = q11EdgeS000G022082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 3 2 q11EdgeS000G022082P08LogH4 q11EdgeS000G022082P08LogH3 q11EdgeS000G022082P08LogH4_exact hBridge32
theorem q11EdgeS000G022082P08LogH2_exact : hsum (q11EdgeS000G022082P08LogY ^ 2) 2 4 = q11EdgeS000G022082P08LogH2 := by
  have hBridge1 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt2 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge6 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge8 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogH2 = N3.frac (335662738706533942160074122465945589032238310555678186681201795448821020768) (1630882950798470550119008558972467937547755931035045477021982401944880544865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P08LogH3 = N3.frac (14283489382632153391024397655216632653457975137679) (96913571228528344444632453270613907706124121046933) := rfl
  have hInt19 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96913571228528344444632453270613907706124121046933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326176590159694110023801711794493587509551186207009095404396480388976108973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132826766523513598420921 : Int) * (14283489382632153391024397655216632653457975137679 : Int) * (326176590159694110023801711794493587509551186207009095404396480388976108973 : Int) = (1897229709367966427254482134290400304537424869733818255361063011968982359 : Int) * 3365644109745466232317881 * 96913571228528344444632453270613907706124121046933 := rfl
  have hBridge23 : ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH3) = N3.frac (1897229709367966427254482134290400304537424869733818255361063011968982359) (326176590159694110023801711794493587509551186207009095404396480388976108973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326176590159694110023801711794493587509551186207009095404396480388976108973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1630882950798470550119008558972467937547755931035045477021982401944880544865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326176590159694110023801711794493587509551186207009095404396480388976108973 + (1897229709367966427254482134290400304537424869733818255361063011968982359 : Int) * 5) * (1630882950798470550119008558972467937547755931035045477021982401944880544865 : Int) = (335662738706533942160074122465945589032238310555678186681201795448821020768 : Int) * 5 * 326176590159694110023801711794493587509551186207009095404396480388976108973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH3)) = N3.frac (335662738706533942160074122465945589032238310555678186681201795448821020768) (1630882950798470550119008558972467937547755931035045477021982401944880544865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1630882950798470550119008558972467937547755931035045477021982401944880544865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1630882950798470550119008558972467937547755931035045477021982401944880544865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335662738706533942160074122465945589032238310555678186681201795448821020768 : Int) * 1630882950798470550119008558972467937547755931035045477021982401944880544865 = (335662738706533942160074122465945589032238310555678186681201795448821020768 : Int) * 1630882950798470550119008558972467937547755931035045477021982401944880544865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH3)) = q11EdgeS000G022082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 2 3 q11EdgeS000G022082P08LogH3 q11EdgeS000G022082P08LogH2 q11EdgeS000G022082P08LogH3_exact hBridge32
theorem q11EdgeS000G022082P08LogH1_exact : hsum (q11EdgeS000G022082P08LogY ^ 2) 1 5 = q11EdgeS000G022082P08LogH1 := by
  have hBridge1 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt2 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge6 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge8 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogH1 = N3.frac (1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683) (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P08LogH2 = N3.frac (335662738706533942160074122465945589032238310555678186681201795448821020768) (1630882950798470550119008558972467937547755931035045477021982401944880544865) := rfl
  have hInt19 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1630882950798470550119008558972467937547755931035045477021982401944880544865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132826766523513598420921 : Int) * (335662738706533942160074122465945589032238310555678186681201795448821020768 : Int) * (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) = (44584996224815934802432645815876766989917652021399095707091556239858663616942734670401596146687328 : Int) * 3365644109745466232317881 * 1630882950798470550119008558972467937547755931035045477021982401944880544865 := rfl
  have hBridge23 : ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH2) = N3.frac (44584996224815934802432645815876766989917652021399095707091556239858663616942734670401596146687328) (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 + (44584996224815934802432645815876766989917652021399095707091556239858663616942734670401596146687328 : Int) * 3) * (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) = (1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683 : Int) * 3 * 5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH2)) = N3.frac (1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683) (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683 : Int) * 5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 = (1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683 : Int) * 5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH2)) = q11EdgeS000G022082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 1 4 q11EdgeS000G022082P08LogH2 q11EdgeS000G022082P08LogH1 q11EdgeS000G022082P08LogH2_exact hBridge32
theorem q11EdgeS000G022082P08LogH0_exact : hsum (q11EdgeS000G022082P08LogY ^ 2) 0 6 = q11EdgeS000G022082P08LogH0 := by
  have hBridge1 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt2 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge6 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge8 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P08LogH0 = N3.frac (18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308) (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P08LogH1 = N3.frac (1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683) (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065) := rfl
  have hInt19 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132826766523513598420921 : Int) * (1874242195237875075436177426172283062381357878800457461275790006048201477671270004559821286534097683 : Int) * (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) = (248949530475378822923499832598504396382194537993271394058932369899504893811898527958904550527740633500762141460012364826043 : Int) * 3365644109745466232317881 * 5488971597039177421901234341069218886174320680337175096706095349425028442162981809668259071162231065 := rfl
  have hBridge23 : ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH1) = N3.frac (248949530475378822923499832598504396382194537993271394058932369899504893811898527958904550527740633500762141460012364826043) (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 + (248949530475378822923499832598504396382194537993271394058932369899504893811898527958904550527740633500762141460012364826043 : Int) * 1) * (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) = (18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308 : Int) * 1 * 18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH1)) = N3.frac (18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308) (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308 : Int) * 18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 = (18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308 : Int) * 18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P08LogY ^ 2) * q11EdgeS000G022082P08LogH1)) = q11EdgeS000G022082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 0 5 q11EdgeS000G022082P08LogH1 q11EdgeS000G022082P08LogH0 q11EdgeS000G022082P08LogH1_exact hBridge32
theorem q11EdgeS000G022082P08LogP0_exact : (q11EdgeS000G022082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P08LogP0 := by
  have hBridge1 : q11EdgeS000G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P08LogP1_exact : (q11EdgeS000G022082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P08LogP1 := by
  have hBridge1 : q11EdgeS000G022082P08LogP1 = N3.frac (132826766523513598420921) (3365644109745466232317881) := rfl
  have hBridge2 : q11EdgeS000G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt4 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge8 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge10 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132826766523513598420921 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1 * 3365644109745466232317881 := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogP0 * (q11EdgeS000G022082P08LogY ^ 2)) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132826766523513598420921 : Int) * 3365644109745466232317881 = (132826766523513598420921 : Int) * 3365644109745466232317881 := rfl
  have hBridge19 : (q11EdgeS000G022082P08LogP0 * (q11EdgeS000G022082P08LogY ^ 2)) = q11EdgeS000G022082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 0 q11EdgeS000G022082P08LogP0 q11EdgeS000G022082P08LogP1 q11EdgeS000G022082P08LogP0_exact hBridge19
theorem q11EdgeS000G022082P08LogP2_exact : (q11EdgeS000G022082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P08LogP2 := by
  have hBridge1 : q11EdgeS000G022082P08LogP2 = N3.frac (17642949905091992744613774074593338544690488241) (11327560273464351948073923109552274926689832330161) := rfl
  have hBridge2 : q11EdgeS000G022082P08LogP1 = N3.frac (132826766523513598420921) (3365644109745466232317881) := rfl
  have hBridge3 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt4 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge8 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge10 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge9.trans hBridge8
  have hInt11 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11327560273464351948073923109552274926689832330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132826766523513598420921 : Int) * (132826766523513598420921 : Int) * (11327560273464351948073923109552274926689832330161 : Int) = (17642949905091992744613774074593338544690488241 : Int) * 3365644109745466232317881 * 3365644109745466232317881 := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogP1 * (q11EdgeS000G022082P08LogY ^ 2)) = N3.frac (17642949905091992744613774074593338544690488241) (11327560273464351948073923109552274926689832330161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11327560273464351948073923109552274926689832330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11327560273464351948073923109552274926689832330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17642949905091992744613774074593338544690488241 : Int) * 11327560273464351948073923109552274926689832330161 = (17642949905091992744613774074593338544690488241 : Int) * 11327560273464351948073923109552274926689832330161 := rfl
  have hBridge19 : (q11EdgeS000G022082P08LogP1 * (q11EdgeS000G022082P08LogY ^ 2)) = q11EdgeS000G022082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 1 q11EdgeS000G022082P08LogP1 q11EdgeS000G022082P08LogP2 q11EdgeS000G022082P08LogP1_exact hBridge19
theorem q11EdgeS000G022082P08LogP3_exact : (q11EdgeS000G022082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P08LogP3 := by
  have hBridge1 : q11EdgeS000G022082P08LogP3 = N3.frac (2343455987829700520337267289106754588239437469627962554992266118889961) (38124536512172038833950849430525224514103385400819244917396991214295908841) := rfl
  have hBridge2 : q11EdgeS000G022082P08LogP2 = N3.frac (17642949905091992744613774074593338544690488241) (11327560273464351948073923109552274926689832330161) := rfl
  have hBridge3 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt4 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge8 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge10 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge9.trans hBridge8
  have hInt11 : (11327560273464351948073923109552274926689832330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38124536512172038833950849430525224514103385400819244917396991214295908841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17642949905091992744613774074593338544690488241 : Int) * (132826766523513598420921 : Int) * (38124536512172038833950849430525224514103385400819244917396991214295908841 : Int) = (2343455987829700520337267289106754588239437469627962554992266118889961 : Int) * 11327560273464351948073923109552274926689832330161 * 3365644109745466232317881 := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogP2 * (q11EdgeS000G022082P08LogY ^ 2)) = N3.frac (2343455987829700520337267289106754588239437469627962554992266118889961) (38124536512172038833950849430525224514103385400819244917396991214295908841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38124536512172038833950849430525224514103385400819244917396991214295908841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38124536512172038833950849430525224514103385400819244917396991214295908841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2343455987829700520337267289106754588239437469627962554992266118889961 : Int) * 38124536512172038833950849430525224514103385400819244917396991214295908841 = (2343455987829700520337267289106754588239437469627962554992266118889961 : Int) * 38124536512172038833950849430525224514103385400819244917396991214295908841 := rfl
  have hBridge19 : (q11EdgeS000G022082P08LogP2 * (q11EdgeS000G022082P08LogY ^ 2)) = q11EdgeS000G022082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 2 q11EdgeS000G022082P08LogP2 q11EdgeS000G022082P08LogP3 q11EdgeS000G022082P08LogP2_exact hBridge19
theorem q11EdgeS000G022082P08LogP4_exact : (q11EdgeS000G022082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P08LogP4 := by
  have hBridge1 : q11EdgeS000G022082P08LogP4 = N3.frac (311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081) (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921) := rfl
  have hBridge2 : q11EdgeS000G022082P08LogP3 = N3.frac (2343455987829700520337267289106754588239437469627962554992266118889961) (38124536512172038833950849430525224514103385400819244917396991214295908841) := rfl
  have hBridge3 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt4 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge8 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge10 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge9.trans hBridge8
  have hInt11 : (38124536512172038833950849430525224514103385400819244917396991214295908841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343455987829700520337267289106754588239437469627962554992266118889961 : Int) * (132826766523513598420921 : Int) * (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 : Int) = (311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081 : Int) * 38124536512172038833950849430525224514103385400819244917396991214295908841 * 3365644109745466232317881 := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogP3 * (q11EdgeS000G022082P08LogY ^ 2)) = N3.frac (311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081) (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081 : Int) * 128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 = (311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081 : Int) * 128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 := rfl
  have hBridge19 : (q11EdgeS000G022082P08LogP3 * (q11EdgeS000G022082P08LogY ^ 2)) = q11EdgeS000G022082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 3 q11EdgeS000G022082P08LogP3 q11EdgeS000G022082P08LogP4 q11EdgeS000G022082P08LogP3_exact hBridge19
theorem q11EdgeS000G022082P08LogP5_exact : (q11EdgeS000G022082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P08LogP5 := by
  have hBridge1 : q11EdgeS000G022082P08LogP5 = N3.frac (41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601) (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401) := rfl
  have hBridge2 : q11EdgeS000G022082P08LogP4 = N3.frac (311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081) (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921) := rfl
  have hBridge3 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt4 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge8 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge10 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge9.trans hBridge8
  have hInt11 : (128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311273681353585555794697011807137585440372297940246132606002521310070754179604896218959274081 : Int) * (132826766523513598420921 : Int) * (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 : Int) = (41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601 : Int) * 128313621748967783888600283297721999936542561358531365897025605570974690855758016329907354910285921 * 3365644109745466232317881 := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogP4 * (q11EdgeS000G022082P08LogY ^ 2)) = N3.frac (41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601) (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601 : Int) * 431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 = (41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601 : Int) * 431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 := rfl
  have hBridge19 : (q11EdgeS000G022082P08LogP4 * (q11EdgeS000G022082P08LogY ^ 2)) = q11EdgeS000G022082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 4 q11EdgeS000G022082P08LogP4 q11EdgeS000G022082P08LogP5 q11EdgeS000G022082P08LogP4_exact hBridge19
theorem q11EdgeS000G022082P08LogP6_exact : (q11EdgeS000G022082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P08LogP6 := by
  have hBridge1 : q11EdgeS000G022082P08LogP6 = N3.frac (5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521) (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281) := rfl
  have hBridge2 : q11EdgeS000G022082P08LogP5 = N3.frac (41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601) (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401) := rfl
  have hBridge3 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hInt4 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge8 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge10 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge9.trans hBridge8
  have hInt11 : (431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41345476598067276899664877772150068892756078513185230793435657000922620219615902950024777619924289956993010043448601 : Int) * (132826766523513598420921 : Int) * (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 : Int) = (5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521 : Int) * 431857985239521170835717381876717931260500345595273917908448994348388836982003244274392279210745752282314212456756270853401 * 3365644109745466232317881 := rfl
  have hBridge15 : (q11EdgeS000G022082P08LogP5 * (q11EdgeS000G022082P08LogY ^ 2)) = N3.frac (5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521) (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521 : Int) * 1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 = (5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521 : Int) * 1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 := rfl
  have hBridge19 : (q11EdgeS000G022082P08LogP5 * (q11EdgeS000G022082P08LogY ^ 2)) = q11EdgeS000G022082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08LogY ^ 2) 5 q11EdgeS000G022082P08LogP5 q11EdgeS000G022082P08LogP6 q11EdgeS000G022082P08LogP5_exact hBridge19
def q11EdgeS000G022082P08LogPositive : QI := ⟨((79845051331 : Rat) / 274877906944), ((319380208763 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P08LogPositive_exact : logPos q11EdgeS000G022082P08LogArgument q11EdgeS000G022082P08LogK = q11EdgeS000G022082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P08LogArgument q11EdgeS000G022082P08LogK q11EdgeS000G022082P08LogDown q11EdgeS000G022082P08LogUp q11EdgeS000G022082P08LogY q11EdgeS000G022082P08LogH0 q11EdgeS000G022082P08LogP6 q11EdgeS000G022082P08LogPositive
    q11EdgeS000G022082P08LogDown_exact q11EdgeS000G022082P08LogUp_exact q11EdgeS000G022082P08LogY_exact q11EdgeS000G022082P08LogH0_exact q11EdgeS000G022082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P08LogDown = N3.frac (735057561365) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082P08LogUp = N3.frac (367528780683) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G022082P08LogY = N3.frac (-364454066411) (1834569189141) := rfl
  have hBridge7 : q11EdgeS000G022082P08LogH0 = N3.frac (18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308) (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265) := rfl
  have hBridge8 : q11EdgeS000G022082P08LogP6 = N3.frac (5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521) (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735057561365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735057561364 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834569189141 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834569189140 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364454066411 : Int) * 1 < (0 : Int) * 1834569189141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364454066410 rfl
  have hBridge16 : q11EdgeS000G022082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082P08LogY) = N3.frac (364454066411) (1834569189141) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364454066411) (1834569189141))
  have hInt18 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364454066411 : Int) * (18722874454610451130895854501769215900303598210679988993475917128136138475819815088585685383431864481133092340999030617999308 : Int) * (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 : Int) = (-6823627729885412761594187810512391128724644737337425478097020946746860608715527205965147228797228736700432092576256162938942169784043588 : Int) * 1834569189141 * 18473924924135072307972354669170711503921403672686717599416984758236633582007916560626780832904123847632330199539018253173265 := rfl
  have hBridge22 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0) = N3.frac (-6823627729885412761594187810512391128724644737337425478097020946746860608715527205965147228797228736700432092576256162938942169784043588) (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6823627729885412761594187810512391128724644737337425478097020946746860608715527205965147228797228736700432092576256162938942169784043588 : Int) * (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 : Int) = (-13647255459770825523188375621024782257449289474674850956194041893493721217431054411930294457594457473400864185152512325877884339568087176 : Int) * 1 * 33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) = N3.frac (-13647255459770825523188375621024782257449289474674850956194041893493721217431054411930294457594457473400864185152512325877884339568087176) (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2666510146541862897478306523154265733184305937880308375306918855161000607822808835205103278000037116449895657434180972555065769294655328468004772865467605931621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364454066411 : Int) * (5491785966894877473291171529200899934314337514474272512471544285498146768868410562265672587970951606417481552213625159737734218074826581521 : Int) * (2666510146541862897478306523154265733184305937880308375306918855161000607822808835205103278000037116449895657434180972555065769294655328468004772865467605931621 : Int) = (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131 : Int) * 1834569189141 * 1453480284267938927756911726015333826592540614357150935822546714104889243909578954459292756290412570432058796013749406927997362610131407990181963281 := rfl
  have hBridge32 : ((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) = N3.frac (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131) (2666510146541862897478306523154265733184305937880308375306918855161000607822808835205103278000037116449895657434180972555065769294655328468004772865467605931621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834569189141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364454066411 : Int) * (-364454066411 : Int) * (3365644109745466232317881 : Int) = (132826766523513598420921 : Int) * 1834569189141 * 1834569189141 := rfl
  have hBridge37 : (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) = N3.frac (132826766523513598420921) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082P08LogY ^ 2) = (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogY) := pow_two q11EdgeS000G022082P08LogY
  have hBridge39 : (q11EdgeS000G022082P08LogY ^ 2) = N3.frac (132826766523513598420921) (3365644109745466232317881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365644109745466232317881 - (132826766523513598420921 : Int) * 1) * (3365644109745466232317881 : Int) = (3232817343221952633896960 : Int) * 1 * 3365644109745466232317881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2)) = N3.frac (3232817343221952633896960) (3365644109745466232317881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2666510146541862897478306523154265733184305937880308375306918855161000607822808835205103278000037116449895657434180972555065769294655328468004772865467605931621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365644109745466232317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2561275038753213805044305891123849126233731078255675368795377301424753643707151352678545496058151800205590876990304611552027062097251253678646366222232699535360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232817343221952633896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131 : Int) * 3365644109745466232317881 * (2561275038753213805044305891123849126233731078255675368795377301424753643707151352678545496058151800205590876990304611552027062097251253678646366222232699535360 : Int) = (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131 : Int) * 2666510146541862897478306523154265733184305937880308375306918855161000607822808835205103278000037116449895657434180972555065769294655328468004772865467605931621 * (3232817343221952633896960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))) = N3.frac (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131) (2561275038753213805044305891123849126233731078255675368795377301424753643707151352678545496058151800205590876990304611552027062097251253678646366222232699535360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2561275038753213805044305891123849126233731078255675368795377301424753643707151352678545496058151800205590876990304611552027062097251253678646366222232699535360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131 : Int) * (1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 : Int) = (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131 : Int) * 1 * 2561275038753213805044305891123849126233731078255675368795377301424753643707151352678545496058151800205590876990304611552027062097251253678646366222232699535360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2)))) = N3.frac (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131) (1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G022082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G022082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G022082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367528780683 : Int) * 1099511627776 - (735057561365 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G022082P08LogUp - q11EdgeS000G022082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735057561365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735057561365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735057561365 : Int) = (1 : Int) * 1099511627776 * (735057561365 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082P08LogUp - q11EdgeS000G022082P08LogDown) / q11EdgeS000G022082P08LogDown) = N3.frac (1) (735057561365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13647255459770825523188375621024782257449289474674850956194041893493721217431054411930294457594457473400864185152512325877884339568087176 : Int) * 1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 - (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131 : Int) * 33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365) * (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) = (-39707175878070634083411279932274527387775379143135202705509284400995959407392831034998497731199385968155654286073425481028894772931568740410321453225276526363551 : Int) * 33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 * 1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) = N3.frac (-39707175878070634083411279932274527387775379143135202705509284400995959407392831034998497731199385968155654286073425481028894772931568740410321453225276526363551) (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39707175878070634083411279932274527387775379143135202705509284400995959407392831034998497731199385968155654286073425481028894772931568740410321453225276526363551 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360) * (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 : Int) = (2731650937492182356102739233577778489559423693280459636359324026355931085599756724507508914253047422137728144840583235806128245821573430743111993891502992810863008834079777937 : Int) * 98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) + ((q11EdgeS000G022082P08LogK : Rat) * L2.lo)) = N3.frac (2731650937492182356102739233577778489559423693280459636359324026355931085599756724507508914253047422137728144840583235806128245821573430743111993891502992810863008834079777937) (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13647255459770825523188375621024782257449289474674850956194041893493721217431054411930294457594457473400864185152512325877884339568087176 : Int) * 1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 + (2001503727493703522106568507243377210421563102249675188011216026774669126718592770379987288001947436504143955421831908026116670056910003508962639391131 : Int) * 33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365) * (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) = (-39707175569839060049380937527862977272295288738214484959059305447268691284093785520335211092681343615855749064435256346066780936909601551646180912845030060129377 : Int) * 33891693468322189544796246135264977514655130177595410875283271782261336791545793811271858879350039099345885046864663448715275021229515365 * 1280637519376606902522152945561924563116865539127837684397688650712376821853575676339272748029075900102795438495152305776013531048625626839323183111116349767680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) = N3.frac (-39707175569839060049380937527862977272295288738214484959059305447268691284093785520335211092681343615855749064435256346066780936909601551646180912845030060129377) (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735057561365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39707175569839060049380937527862977272295288738214484959059305447268691284093785520335211092681343615855749064435256346066780936909601551646180912845030060129377 : Int) * 735057561365 + (1 : Int) * 98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360) * (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) = (-39707175569704908529588552960078107687684906377999283955182691850631382408997083704526762910066104297279885189976416605505768977956384720681809634219909750127713 : Int) * 98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 * 735057561365 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) + ((q11EdgeS000G022082P08LogUp - q11EdgeS000G022082P08LogDown) / q11EdgeS000G022082P08LogDown)) = N3.frac (-39707175569704908529588552960078107687684906377999283955182691850631382408997083704526762910066104297279885189976416605505768977956384720681809634219909750127713) (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39707175569704908529588552960078107687684906377999283955182691850631382408997083704526762910066104297279885189976416605505768977956384720681809634219909750127713 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360) * (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 : Int) = (2731650966900229608178061962801832676531534302520437181304715795467318386100089495482296420014766839514617669080623797466040454735310799066749466129672753467454985486182816623 : Int) * 98609088991998731494205776808268191359998646512843501698622026104853015282725327078124001598238844307915248764126727544753041890744173266627885099555958932111360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) + ((q11EdgeS000G022082P08LogUp - q11EdgeS000G022082P08LogDown) / q11EdgeS000G022082P08LogDown)) + ((q11EdgeS000G022082P08LogK : Rat) * L2.hi)) = N3.frac (2731650966900229608178061962801832676531534302520437181304715795467318386100089495482296420014766839514617669080623797466040454735310799066749466129672753467454985486182816623) (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319380205324 : Int) * 9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 ≤ (2731650937492182356102739233577778489559423693280459636359324026355931085599756724507508914253047422137728144840583235806128245821573430743111993891502992810863008834079777937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6176638954382849506989376672251269010277405523470730381628745979817253649988450431132048832334014829518981732790638466634064062662521005847125165793073274504124542555481178112 rfl
  have hInt115 : (2731650937492182356102739233577778489559423693280459636359324026355931085599756724507508914253047422137728144840583235806128245821573430743111993891502992810863008834079777937 : Int) * 1099511627776 < ((319380205324 : Int)+1) * 9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3227456599205896706371007010788223726538871647935395802703341165497250523550265606439286158953106400407628142328258737264655905250550938068040268048246661495875457444518821887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) + ((q11EdgeS000G022082P08LogK : Rat) * L2.lo))) = N3.frac (319380205324) 1099511627776 := root129_rdn_cert (319380205324 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319380208763 : Int)-1) * 9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 < (2731650966900229608178061962801832676531534302520437181304715795467318386100089495482296420014766839514617669080623797466040454735310799066749466129672753467454985486182816623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9386029559135256143660978914208828515683266885804813733606948219247249268047929976657444175861367222723438380977420810833964990802275303408407117884900099919323461875241320447 rfl
  have hInt119 : (2731650966900229608178061962801832676531534302520437181304715795467318386100089495482296420014766839514617669080623797466040454735310799066749466129672753467454985486182816623 : Int) * 1099511627776 ≤ (319380208763 : Int) * 9404095553588746213360383683039492736816277171406126184332087145314504173538716037571334991287121229926609875118897203898719967913071943915165433841319936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18065994453490069699404768830664221133010285601312450725138926067254905490786060913890815425754007203171494141476393064754977110796640506758315956419836080676538124758679552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) + ((q11EdgeS000G022082P08LogUp - q11EdgeS000G022082P08LogDown) / q11EdgeS000G022082P08LogDown)) + ((q11EdgeS000G022082P08LogK : Rat) * L2.hi))) = N3.frac (319380208763) 1099511627776 := root129_rup_cert (319380208763 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082P08LogPositive.lo = N3.frac (79845051331) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G022082P08LogPositive.hi = N3.frac (319380208763) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319380205324 : Int) * 274877906944 = (79845051331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) + ((q11EdgeS000G022082P08LogK : Rat) * L2.lo))) = q11EdgeS000G022082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319380208763 : Int) * 1099511627776 = (319380208763 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082P08LogY * q11EdgeS000G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P08LogY) * q11EdgeS000G022082P08LogP6) / ((1 : Rat) - (q11EdgeS000G022082P08LogY ^ 2))))) + ((q11EdgeS000G022082P08LogUp - q11EdgeS000G022082P08LogDown) / q11EdgeS000G022082P08LogDown)) + ((q11EdgeS000G022082P08LogK : Rat) * L2.hi))) = q11EdgeS000G022082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082P08LogValue : QI := ⟨((79845051331 : Rat) / 274877906944), ((319380208763 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P08LogValue_exact : logI q11EdgeS000G022082P08LogArgument = q11EdgeS000G022082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P08LogArgument q11EdgeS000G022082P08LogK q11EdgeS000G022082P08LogPositive q11EdgeS000G022082P08LogValue q11EdgeS000G022082P08LogK_exact q11EdgeS000G022082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P08LogArgument = N3.frac (33446464574573713685727558189128912872162081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (33446464574573713685727558189128912872162081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33446464574573713685727558189128912872162080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P08LogPositive.lo = N3.frac (79845051331) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G022082P08LogPositive.hi = N3.frac (319380208763) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082P08LogValue.lo = N3.frac (79845051331) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G022082P08LogValue.hi = N3.frac (319380208763) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79845051331 : Int) * 274877906944 = (79845051331 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G022082P08LogPositive.lo = q11EdgeS000G022082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319380208763 : Int) * 1099511627776 = (319380208763 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082P08LogPositive.hi = q11EdgeS000G022082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P08AtanMagnitude : Rat := ((825702084469271498713 : Rat) / 28230787950000000000)
def q11EdgeS000G022082P08AtanReduced : Rat := ((28230787950000000000 : Rat) / 825702084469271498713)
def q11EdgeS000G022082P08AtanRatio : Rat := ((28230787950000000000 : Rat) / 825702084469271498713)
def q11EdgeS000G022082P08AtanDown : Rat := ((9398086851 : Rat) / 274877906944)
def q11EdgeS000G022082P08AtanUp : Rat := ((37592347405 : Rat) / 1099511627776)
def q11EdgeS000G022082P08AtanIndex : Nat := 0
theorem q11EdgeS000G022082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P08AtanArgument = q11EdgeS000G022082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P08AtanArgument = N3.frac (825702084469271498713) (28230787950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28230787950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28230787949999999999 rfl
  have hInt5 : (0 : Int) * 28230787950000000000 ≤ (825702084469271498713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 825702084469271498713 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P08AtanMagnitude = N3.frac (825702084469271498713) (28230787950000000000) := rfl
  have hInt8 : (28230787950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28230787950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (825702084469271498713 : Int) * 28230787950000000000 = (825702084469271498713 : Int) * 28230787950000000000 := rfl
  have hBridge11 : q11EdgeS000G022082P08AtanArgument = q11EdgeS000G022082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P08AtanMagnitude = q11EdgeS000G022082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P08AtanMagnitude = N3.frac (825702084469271498713) (28230787950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28230787950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28230787949999999999 rfl
  have hInt5 : (1 : Int) * 28230787950000000000 < (825702084469271498713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797471296519271498712 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (28230787950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 28230787950000000000 * (825702084469271498713 : Int) = (28230787950000000000 : Int) * 1 * (825702084469271498713 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P08AtanMagnitude) = N3.frac (28230787950000000000) (825702084469271498713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P08AtanReduced = N3.frac (28230787950000000000) (825702084469271498713) := rfl
  have hInt14 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28230787950000000000 : Int) * 825702084469271498713 = (28230787950000000000 : Int) * 825702084469271498713 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P08AtanMagnitude) = q11EdgeS000G022082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P08AtanIndex_exact : atIdx q11EdgeS000G022082P08AtanReduced = q11EdgeS000G022082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P08AtanReduced = N3.frac (28230787950000000000) (825702084469271498713) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (825702084469271498713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825702084469271498712 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (28230787950000000000 : Int) * 8 < (1 : Int) * 825702084469271498713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599855780869271498712 rfl
  have hBridge13 : q11EdgeS000G022082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P08AtanIndex]
theorem q11EdgeS000G022082P08AtanRatio_exact : (q11EdgeS000G022082P08AtanReduced - (q11EdgeS000G022082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P08AtanReduced * ((q11EdgeS000G022082P08AtanIndex : Rat) / 4)) = q11EdgeS000G022082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P08AtanReduced = N3.frac (28230787950000000000) (825702084469271498713) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((28230787950000000000 : Int) * 1 - (0 : Int) * 825702084469271498713) * (825702084469271498713 : Int) = (28230787950000000000 : Int) * 825702084469271498713 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P08AtanReduced - ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (28230787950000000000) (825702084469271498713) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28230787950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 825702084469271498713 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P08AtanReduced * ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P08AtanReduced * ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (28230787950000000000 : Int) * 1 * (825702084469271498713 : Int) = (28230787950000000000 : Int) * 825702084469271498713 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P08AtanReduced - ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P08AtanReduced * ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (28230787950000000000) (825702084469271498713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P08AtanRatio = N3.frac (28230787950000000000) (825702084469271498713) := rfl
  have hInt35 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (825702084469271498713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (28230787950000000000 : Int) * 825702084469271498713 = (28230787950000000000 : Int) * 825702084469271498713 := rfl
  have hBridge38 : ((q11EdgeS000G022082P08AtanReduced - ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P08AtanReduced * ((q11EdgeS000G022082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P08AtanDown_exact : rdn q11EdgeS000G022082P08AtanRatio = q11EdgeS000G022082P08AtanDown := by
  have hBridge1 : q11EdgeS000G022082P08AtanRatio = N3.frac (28230787950000000000) (825702084469271498713) := rfl
  have hInt2 : 0 < (825702084469271498713 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37592347404 : Int) * 825702084469271498713 ≤ (28230787950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 727778956785165108948 rfl
  have hInt4 : (28230787950000000000 : Int) * 1099511627776 < ((37592347404 : Int)+1) * 825702084469271498713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97923127684106389764 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P08AtanRatio) = N3.frac (37592347404) 1099511627776 := root129_rdn_cert (37592347404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37592347404 : Int) * 274877906944 = (9398086851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P08AtanRatio) = q11EdgeS000G022082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P08AtanUp_exact : rup q11EdgeS000G022082P08AtanRatio = q11EdgeS000G022082P08AtanUp := by
  have hBridge1 : q11EdgeS000G022082P08AtanRatio = N3.frac (28230787950000000000) (825702084469271498713) := rfl
  have hInt2 : 0 < (825702084469271498713 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37592347405 : Int)-1) * 825702084469271498713 < (28230787950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727778956785165108947 rfl
  have hInt4 : (28230787950000000000 : Int) * 1099511627776 ≤ (37592347405 : Int) * 825702084469271498713 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97923127684106389765 rfl
  have hBridge5 : (rup q11EdgeS000G022082P08AtanRatio) = N3.frac (37592347405) 1099511627776 := root129_rup_cert (37592347405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P08AtanUp = N3.frac (37592347405) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37592347405 : Int) * 1099511627776 = (37592347405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P08AtanRatio) = q11EdgeS000G022082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P08AtanH0 : Rat := ((947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G022082P08AtanH1 : Rat := ((12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G022082P08AtanH2 : Rat := ((33186946223629806709232302513917363032084575519630197285174527323898837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G022082P08AtanH3 : Rat := ((62741856940975981226990795925585790239967136055 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G022082P08AtanH4 : Rat := ((830341584656927105744687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G022082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P08AtanP1 : Rat := ((88324036458939096201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G022082P08AtanP2 : Rat := ((7801135416400002719954268493790732632401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G022082P08AtanP3 : Rat := ((689027768939234867981567770188992136082969105179752508608601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G022082P08AtanP4 : Rat := ((60857713785010443826423149870538533808675984125798488521237708579329814995024801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G022082P08AtanP5 : Rat := ((5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G022082P08AtanP6 : Rat := ((474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G022082P08AtanH6_exact : hsum (-q11EdgeS000G022082P08AtanDown ^ 2) 6 0 = q11EdgeS000G022082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge8 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (-88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P08AtanH5_exact : hsum (-q11EdgeS000G022082P08AtanDown ^ 2) 5 1 = q11EdgeS000G022082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge8 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (-88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-88324036458939096201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH6)) = q11EdgeS000G022082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P08AtanDown ^ 2) 5 0 q11EdgeS000G022082P08AtanH6 q11EdgeS000G022082P08AtanH5 q11EdgeS000G022082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ecdc76bd8069a68 : q11EdgeS000G022082P08AtanH4 = N3.frac (830341584656927105744687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanH4_exact : hsum (-q11EdgeS000G022082P08AtanDown ^ 2) 4 2 = q11EdgeS000G022082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge8 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (-88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P08AtanH4 = N3.frac (830341584656927105744687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0ecdc76bd8069a68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-88324036458939096201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-88324036458939096201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH5) = N3.frac (-88324036458939096201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-88324036458939096201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830341584656927105744687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH5)) = N3.frac (830341584656927105744687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830341584656927105744687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830341584656927105744687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH5)) = q11EdgeS000G022082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P08AtanDown ^ 2) 4 1 q11EdgeS000G022082P08AtanH5 q11EdgeS000G022082P08AtanH4 q11EdgeS000G022082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7707b90e5d37ee1c : q11EdgeS000G022082P08AtanH3 = N3.frac (62741856940975981226990795925585790239967136055) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanH3_exact : hsum (-q11EdgeS000G022082P08AtanDown ^ 2) 3 3 = q11EdgeS000G022082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge8 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (-88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P08AtanH3 = N3.frac (62741856940975981226990795925585790239967136055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7707b90e5d37ee1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P08AtanH4 = N3.frac (830341584656927105744687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0ecdc76bd8069a68
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-88324036458939096201 : Int) * (830341584656927105744687 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-8148791155179077081969532884570822981959343 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH4) = N3.frac (-8148791155179077081969532884570822981959343) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-8148791155179077081969532884570822981959343 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62741856940975981226990795925585790239967136055 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH4)) = N3.frac (62741856940975981226990795925585790239967136055) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62741856940975981226990795925585790239967136055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62741856940975981226990795925585790239967136055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH4)) = q11EdgeS000G022082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P08AtanDown ^ 2) 3 2 q11EdgeS000G022082P08AtanH4 q11EdgeS000G022082P08AtanH3 q11EdgeS000G022082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4f0691830180933 : q11EdgeS000G022082P08AtanH2 = N3.frac (33186946223629806709232302513917363032084575519630197285174527323898837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanH2_exact : hsum (-q11EdgeS000G022082P08AtanDown ^ 2) 2 4 = q11EdgeS000G022082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge8 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (-88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P08AtanH2 = N3.frac (33186946223629806709232302513917363032084575519630197285174527323898837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4f0691830180933
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P08AtanH3 = N3.frac (62741856940975981226990795925585790239967136055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7707b90e5d37ee1c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-88324036458939096201 : Int) * (62741856940975981226990795925585790239967136055 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-5541614059956303559492014658164391567277281787957602309024100627055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH3) = N3.frac (-5541614059956303559492014658164391567277281787957602309024100627055) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-5541614059956303559492014658164391567277281787957602309024100627055 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33186946223629806709232302513917363032084575519630197285174527323898837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH3)) = N3.frac (33186946223629806709232302513917363032084575519630197285174527323898837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33186946223629806709232302513917363032084575519630197285174527323898837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33186946223629806709232302513917363032084575519630197285174527323898837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH3)) = q11EdgeS000G022082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P08AtanDown ^ 2) 2 3 q11EdgeS000G022082P08AtanH3 q11EdgeS000G022082P08AtanH2 q11EdgeS000G022082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97ff937f7698d268 : q11EdgeS000G022082P08AtanH1 = N3.frac (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanH1_exact : hsum (-q11EdgeS000G022082P08AtanDown ^ 2) 1 5 = q11EdgeS000G022082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge8 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (-88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P08AtanH1 = N3.frac (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_97ff937f7698d268
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P08AtanH2 = N3.frac (33186946223629806709232302513917363032084575519630197285174527323898837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4f0691830180933
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-88324036458939096201 : Int) * (33186946223629806709232302513917363032084575519630197285174527323898837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2931205048216730204003128940341526591762362017186640305674669893444345966123643440335018237 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH2) = N3.frac (-2931205048216730204003128940341526591762362017186640305674669893444345966123643440335018237) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2931205048216730204003128940341526591762362017186640305674669893444345966123643440335018237 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH2)) = N3.frac (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH2)) = q11EdgeS000G022082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P08AtanDown ^ 2) 1 4 q11EdgeS000G022082P08AtanH2 q11EdgeS000G022082P08AtanH1 q11EdgeS000G022082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_439143506387e049 : q11EdgeS000G022082P08AtanH0 = N3.frac (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanH0_exact : hsum (-q11EdgeS000G022082P08AtanDown ^ 2) 0 6 = q11EdgeS000G022082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge8 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (-88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P08AtanH0 = N3.frac (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_439143506387e049
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P08AtanH1 = N3.frac (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_97ff937f7698d268
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-88324036458939096201 : Int) * (12539347999075784100801616053780744892301758218930607383001601158342655768643783179768722781449 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-369175276613898186431029234573202533098941295227212949185778549952610371530318102091174650221061716563440969725083 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH1) = N3.frac (-369175276613898186431029234573202533098941295227212949185778549952610371530318102091174650221061716563440969725083) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-369175276613898186431029234573202533098941295227212949185778549952610371530318102091174650221061716563440969725083 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH1)) = N3.frac (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P08AtanDown ^ 2)) * q11EdgeS000G022082P08AtanH1)) = q11EdgeS000G022082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P08AtanDown ^ 2) 0 5 q11EdgeS000G022082P08AtanH1 q11EdgeS000G022082P08AtanH0 q11EdgeS000G022082P08AtanH1_exact hBridge33
theorem q11EdgeS000G022082P08AtanP0_exact : (q11EdgeS000G022082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d5ff2fc97ffcd01 : q11EdgeS000G022082P08AtanP1 = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanP1_exact : (q11EdgeS000G022082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P08AtanP1 = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1d5ff2fc97ffcd01
  have hBridge2 : q11EdgeS000G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge10 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (88324036458939096201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08AtanP0 * (q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88324036458939096201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (88324036458939096201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P08AtanP0 * (q11EdgeS000G022082P08AtanDown ^ 2)) = q11EdgeS000G022082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08AtanDown ^ 2) 0 q11EdgeS000G022082P08AtanP0 q11EdgeS000G022082P08AtanP1 q11EdgeS000G022082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1db57c0e45598a17 : q11EdgeS000G022082P08AtanP2 = N3.frac (7801135416400002719954268493790732632401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanP2_exact : (q11EdgeS000G022082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P08AtanP2 = N3.frac (7801135416400002719954268493790732632401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1db57c0e45598a17
  have hBridge2 : q11EdgeS000G022082P08AtanP1 = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1d5ff2fc97ffcd01
  have hBridge3 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge10 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88324036458939096201 : Int) * (88324036458939096201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (7801135416400002719954268493790732632401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08AtanP1 * (q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (7801135416400002719954268493790732632401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7801135416400002719954268493790732632401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (7801135416400002719954268493790732632401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P08AtanP1 * (q11EdgeS000G022082P08AtanDown ^ 2)) = q11EdgeS000G022082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08AtanDown ^ 2) 1 q11EdgeS000G022082P08AtanP1 q11EdgeS000G022082P08AtanP2 q11EdgeS000G022082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_424ec29162203d30 : q11EdgeS000G022082P08AtanP3 = N3.frac (689027768939234867981567770188992136082969105179752508608601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanP3_exact : (q11EdgeS000G022082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P08AtanP3 = N3.frac (689027768939234867981567770188992136082969105179752508608601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_424ec29162203d30
  have hBridge2 : q11EdgeS000G022082P08AtanP2 = N3.frac (7801135416400002719954268493790732632401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1db57c0e45598a17
  have hBridge3 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge10 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7801135416400002719954268493790732632401 : Int) * (88324036458939096201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (689027768939234867981567770188992136082969105179752508608601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08AtanP2 * (q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (689027768939234867981567770188992136082969105179752508608601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (689027768939234867981567770188992136082969105179752508608601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (689027768939234867981567770188992136082969105179752508608601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P08AtanP2 * (q11EdgeS000G022082P08AtanDown ^ 2)) = q11EdgeS000G022082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08AtanDown ^ 2) 2 q11EdgeS000G022082P08AtanP2 q11EdgeS000G022082P08AtanP3 q11EdgeS000G022082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_acc4fec04b711495 : q11EdgeS000G022082P08AtanP4 = N3.frac (60857713785010443826423149870538533808675984125798488521237708579329814995024801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanP4_exact : (q11EdgeS000G022082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P08AtanP4 = N3.frac (60857713785010443826423149870538533808675984125798488521237708579329814995024801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_acc4fec04b711495
  have hBridge2 : q11EdgeS000G022082P08AtanP3 = N3.frac (689027768939234867981567770188992136082969105179752508608601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_424ec29162203d30
  have hBridge3 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge10 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (689027768939234867981567770188992136082969105179752508608601 : Int) * (88324036458939096201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (60857713785010443826423149870538533808675984125798488521237708579329814995024801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08AtanP3 * (q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (60857713785010443826423149870538533808675984125798488521237708579329814995024801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60857713785010443826423149870538533808675984125798488521237708579329814995024801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (60857713785010443826423149870538533808675984125798488521237708579329814995024801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P08AtanP3 * (q11EdgeS000G022082P08AtanDown ^ 2)) = q11EdgeS000G022082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08AtanDown ^ 2) 3 q11EdgeS000G022082P08AtanP3 q11EdgeS000G022082P08AtanP4 q11EdgeS000G022082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15681ab12f279fd0 : q11EdgeS000G022082P08AtanP5 = N3.frac (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanP5_exact : (q11EdgeS000G022082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P08AtanP5 = N3.frac (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15681ab12f279fd0
  have hBridge2 : q11EdgeS000G022082P08AtanP4 = N3.frac (60857713785010443826423149870538533808675984125798488521237708579329814995024801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_acc4fec04b711495
  have hBridge3 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge10 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60857713785010443826423149870538533808675984125798488521237708579329814995024801 : Int) * (88324036458939096201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08AtanP4 * (q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P08AtanP4 * (q11EdgeS000G022082P08AtanDown ^ 2)) = q11EdgeS000G022082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08AtanDown ^ 2) 4 q11EdgeS000G022082P08AtanP4 q11EdgeS000G022082P08AtanP5 q11EdgeS000G022082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4483e2ea2a25c039 : q11EdgeS000G022082P08AtanP6 = N3.frac (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanP6_exact : (q11EdgeS000G022082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P08AtanP6 = N3.frac (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4483e2ea2a25c039
  have hBridge2 : q11EdgeS000G022082P08AtanP5 = N3.frac (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15681ab12f279fd0
  have hBridge3 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398086851 : Int) * (9398086851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (88324036458939096201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P08AtanDown ^ 2) = (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanDown) := pow_two q11EdgeS000G022082P08AtanDown
  have hBridge10 : (q11EdgeS000G022082P08AtanDown ^ 2) = N3.frac (88324036458939096201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5375198931154942862252807951443361323673239597559892636043567546506942404771759348526055482519881001 : Int) * (88324036458939096201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P08AtanP5 * (q11EdgeS000G022082P08AtanDown ^ 2)) = N3.frac (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P08AtanP5 * (q11EdgeS000G022082P08AtanDown ^ 2)) = q11EdgeS000G022082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P08AtanDown ^ 2) 5 q11EdgeS000G022082P08AtanP5 q11EdgeS000G022082P08AtanP6 q11EdgeS000G022082P08AtanP5_exact hBridge19
def q11EdgeS000G022082P08AtanSeries : QI := ⟨((8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Rat) / (5005 * 2 ^ 494)), ((8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G022082P08AtanShifted : QI := ⟨((8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Rat) / (5005 * 2 ^ 494)), ((8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G022082P08AtanPositive : QI := ⟨((7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G022082P08AtanValue : QI := ⟨((844765558239 : Rat) / 549755813888), ((26398923695 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_1468f15643692423 : q11EdgeS000G022082P08AtanSeries.lo = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05708877a2ddd075 : q11EdgeS000G022082P08AtanSeries.hi = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanSeries_exact : atser q11EdgeS000G022082P08AtanRatio = q11EdgeS000G022082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P08AtanRatio q11EdgeS000G022082P08AtanDown q11EdgeS000G022082P08AtanUp q11EdgeS000G022082P08AtanH0 q11EdgeS000G022082P08AtanP6 q11EdgeS000G022082P08AtanSeries
    q11EdgeS000G022082P08AtanDown_exact q11EdgeS000G022082P08AtanUp_exact q11EdgeS000G022082P08AtanH0_exact q11EdgeS000G022082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P08AtanDown = N3.frac (9398086851) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G022082P08AtanUp = N3.frac (37592347405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P08AtanH0 = N3.frac (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_439143506387e049
  have hBridge7 : q11EdgeS000G022082P08AtanP6 = N3.frac (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4483e2ea2a25c039
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9398086851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9398086851 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (9398086851 : Int) * (947741598824128257859033373175132504651632284900347597498320031489710069755121312235064607107947220890346045047032677 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (8906957858054756841722518956007388912149201712409042601378401982533350148367898394426226105196679914251553678796371478281030127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanH0) = N3.frac (8906957858054756841722518956007388912149201712409042601378401982533350148367898394426226105196679914251553678796371478281030127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9398086851 : Int) * (474759266369379634308390748900469417522965405779581075695909048898541181462578626300464616477303804895295176613011177201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4461828818656473250220875576211544340550210170584960311786158506945295910585465136388039287306106828718743031090463059968749084051 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanP6) = N3.frac (4461828818656473250220875576211544340550210170584960311786158506945295910585465136388039287306106828718743031090463059968749084051) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4461828818656473250220875576211544340550210170584960311786158506945295910585465136388039287306106828718743031090463059968749084051 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4461828818656473250220875576211544340550210170584960311786158506945295910585465136388039287306106828718743031090463059968749084051 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanP6) / (13 : Rat)) = N3.frac (4461828818656473250220875576211544340550210170584960311786158506945295910585465136388039287306106828718743031090463059968749084051) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8906957858054756841722518956007388912149201712409042601378401982533350148367898394426226105196679914251553678796371478281030127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4461828818656473250220875576211544340550210170584960311786158506945295910585465136388039287306106828718743031090463059968749084051 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanH0) - ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanP6) / (13 : Rat))) = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8906957858054756841722518956007388912149201712409042601378401982533350148367898394426226105196679914251553678796371478281030127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4461828818656473250220875576211544340550210170584960311786158506945295910585465136388039287306106828718743031090463059968749084051 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8748879204667719667288662902259931191110329271906720038754741405563086427446622137397536703417939009300783476989493811504334784796858967047857633393171 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanH0) + ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanP6) / (13 : Rat))) = N3.frac (8748879204667719667288662902259931191110329271906720038754741405563086427446622137397536703417939009300783476989493811504334784796858967047857633393171) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37592347405 : Int) * 274877906944 - (9398086851 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G022082P08AtanUp - q11EdgeS000G022082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((8748879204667719667288662902259931191110329271906720038754741405563086427446622137397536703417939009300783476989493811504334784796858967047857633393171 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanH0) + ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P08AtanUp - q11EdgeS000G022082P08AtanDown)) = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P08AtanSeries.lo = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1468f15643692423
  have hBridge52 : q11EdgeS000G022082P08AtanSeries.hi = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05708877a2ddd075
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanH0) - ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanP6) / (13 : Rat))) = q11EdgeS000G022082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanH0) + ((q11EdgeS000G022082P08AtanDown * q11EdgeS000G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P08AtanUp - q11EdgeS000G022082P08AtanDown)) = q11EdgeS000G022082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf82c4ea90ef3c4f : q11EdgeS000G022082P08AtanShifted.lo = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19c808b51e6cd5cb : q11EdgeS000G022082P08AtanShifted.hi = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanShifted_exact : atanS q11EdgeS000G022082P08AtanReduced = q11EdgeS000G022082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P08AtanReduced q11EdgeS000G022082P08AtanRatio q11EdgeS000G022082P08AtanIndex q11EdgeS000G022082P08AtanSeries q11EdgeS000G022082P08AtanShifted
    q11EdgeS000G022082P08AtanIndex_exact q11EdgeS000G022082P08AtanRatio_exact q11EdgeS000G022082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P08AtanSeries.lo = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1468f15643692423
  have hBridge5 : q11EdgeS000G022082P08AtanSeries.hi = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05708877a2ddd075
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P08AtanSeries.lo) = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P08AtanSeries.hi) = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P08AtanShifted.lo = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf82c4ea90ef3c4f
  have hBridge17 : q11EdgeS000G022082P08AtanShifted.hi = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19c808b51e6cd5cb
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P08AtanSeries.lo) = q11EdgeS000G022082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P08AtanSeries.hi) = q11EdgeS000G022082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1203a57d956e42f6 : q11EdgeS000G022082P08AtanPositive.lo = N3.frac (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d119ebb0d1d5130 : q11EdgeS000G022082P08AtanPositive.hi = N3.frac (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P08AtanPositive_exact : atanP q11EdgeS000G022082P08AtanMagnitude = q11EdgeS000G022082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P08AtanMagnitude q11EdgeS000G022082P08AtanReduced q11EdgeS000G022082P08AtanShifted q11EdgeS000G022082P08AtanPositive
    q11EdgeS000G022082P08AtanReduced_exact q11EdgeS000G022082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P08AtanMagnitude = N3.frac (825702084469271498713) (28230787950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28230787950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28230787949999999999 rfl
  have hInt7 : (1 : Int) * 28230787950000000000 < (825702084469271498713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797471296519271498712 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P08AtanShifted.lo = N3.frac (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf82c4ea90ef3c4f
  have hBridge24 : q11EdgeS000G022082P08AtanShifted.hi = N3.frac (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19c808b51e6cd5cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (8748879204900540647455031701440690593253014884350878439410103126632453368048164514166020326217784526665416222309917262425253966912528770641535480003091 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P08AtanShifted.hi) = N3.frac (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (8748879204667719663853054711894446788440255078223830896531079574212666987371280087049658852267130854281993225763791553390902650857202410871920838673901 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P08AtanShifted.lo) = N3.frac (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P08AtanPositive.lo = N3.frac (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1203a57d956e42f6
  have hBridge46 : q11EdgeS000G022082P08AtanPositive.hi = N3.frac (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d119ebb0d1d5130
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P08AtanShifted.hi) = q11EdgeS000G022082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P08AtanShifted.lo) = q11EdgeS000G022082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P08AtanValue_exact : atanI q11EdgeS000G022082P08AtanArgument = q11EdgeS000G022082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P08AtanArgument q11EdgeS000G022082P08AtanMagnitude q11EdgeS000G022082P08AtanPositive q11EdgeS000G022082P08AtanValue
    q11EdgeS000G022082P08AtanMagnitude_exact q11EdgeS000G022082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P08AtanArgument = N3.frac (825702084469271498713) (28230787950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28230787950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28230787949999999999 rfl
  have hInt7 : (0 : Int) * 28230787950000000000 ≤ (825702084469271498713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 825702084469271498713 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P08AtanPositive.lo = N3.frac (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1203a57d956e42f6
  have hBridge10 : q11EdgeS000G022082P08AtanPositive.hi = N3.frac (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d119ebb0d1d5130
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689531116478 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1075224460196717902792827178695880687672271849296340218826878323240160953326812106235959737465390556016589992765356212632481788229694694417121841965709442032894738432 rfl
  have hInt13 : (7502713977051518290797723267430204377822763110728169798777421443521508852702090268861135898997301182068304502829181439378041223342408881657041221304216948662693275257 : Int) * 1099511627776 < ((1689531116478 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3807385381781888696602452238527493487412644933215591221813771858923897031920977558983456526857352355125576816691718833489929811231192139319747636434290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P08AtanPositive.lo) = N3.frac (1689531116478) 1099511627776 := root129_rdn_cert (1689531116478 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689531116480 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1075224559089075254951470032326593088384959100436399161054798161371568279369311007409397024162403030331570075071804258280013123013691976997704065398469607343075098623 rfl
  have hInt17 : (7502713977055958998669769239566928538078283663052000436568720957861997174697867151575780832515433396545513625558306401740956329012453625016803949187713513873858091399 : Int) * 1099511627776 ≤ (1689531116480 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3807385282889531344443809384896781086699957682075532279585852020792489705878478657810019240160339880810596734385270787842398476447194856739165413001530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G022082P08AtanPositive.hi) = N3.frac (1689531116480) 1099511627776 := root129_rup_cert (1689531116480 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P08AtanValue.lo = N3.frac (844765558239) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G022082P08AtanValue.hi = N3.frac (26398923695) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689531116478 : Int) * 549755813888 = (844765558239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P08AtanPositive.lo) = q11EdgeS000G022082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689531116480 : Int) * 17179869184 = (26398923695 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P08AtanPositive.hi) = q11EdgeS000G022082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P08 : EV := ⟨⟨((-31854327603 : Rat) / 34359738368), ((-1019338481307 : Rat) / 1099511627776)⟩, ⟨((79845051331 : Rat) / 549755813888), ((319380208763 : Rat) / 2199023255552)⟩, ⟨((844765558239 : Rat) / 549755813888), ((26398923695 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS000G022082P08AtU_exact : edge q11EdgeS000G022082P08U q11EdgeS000G022082Y = q11EdgeS000G022082P08 := by
  refine q11Edge082_exact q11EdgeS000G022082P08U q11EdgeS000G022082Y q11EdgeS000G022082P08LogArgument q11EdgeS000G022082P08AtanArgument q11EdgeS000G022082P08LogValue q11EdgeS000G022082P08AtanValue q11EdgeS000G022082P08
    q11EdgeS000G022082P08LogArgument_exact q11EdgeS000G022082P08AtanArgument_exact q11EdgeS000G022082P08LogValue_exact q11EdgeS000G022082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P08U = N3.frac (5779914591284900490991) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (5779914591284900490991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779914591284900490991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P08LogValue.lo = N3.frac (79845051331) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G022082P08LogValue.hi = N3.frac (319380208763) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79845051331 : Int) * (549755813888 : Int) = (79845051331 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.lo) = N3.frac (79845051331) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319380208763 : Int) * (2199023255552 : Int) = (319380208763 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.hi) = N3.frac (319380208763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P08AtanValue.lo = N3.frac (844765558239) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G022082P08AtanValue.hi = N3.frac (26398923695) (17179869184) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79845051331 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469910762557 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.lo) - (1 : Rat)) = N3.frac (-469910762557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5779914591284900490991 : Int) * (-469910762557 : Int) * (2749597856445755362726861864960000 : Int) = (-2716044073105018576161444518623987 : Int) * 5001489364887230045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2716044073105018576161444518623987) (2749597856445755362726861864960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (844765558239 : Int) * (4296246650696492754260721664 : Int) = (260841845929312642094296875 : Int) * 1000297872977446009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.lo) = N3.frac (260841845929312642094296875) (4296246650696492754260721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2716044073105018576161444518623987 : Int) * 4296246650696492754260721664 + (260841845929312642094296875 : Int) * 2749597856445755362726861864960000) * (2749597856445755362726861864960000 : Int) = (-2549105291710258485221094518623987 : Int) * 2749597856445755362726861864960000 * 4296246650696492754260721664 := rfl
  have hBridge57 : ((q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.lo)) = N3.frac (-2549105291710258485221094518623987) (2749597856445755362726861864960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319380208763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879643046789 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879643046789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5779914591284900490991 : Int) * (-1879643046789 : Int) * (10998391425783021450907447459840000 : Int) = (-10864176272542948025217005285977899 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10864176272542948025217005285977899) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134257707834265398570647552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (26398923695 : Int) * (134257707834265398570647552 : Int) = (8151307685300669260546875 : Int) * 1000297872977446009 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.hi) = N3.frac (8151307685300669260546875) (134257707834265398570647552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134257707834265398570647552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10864176272542948025217005285977899 : Int) * 134257707834265398570647552 + (8151307685300669260546875 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (-10196421146963117199393005285977899 : Int) * 10998391425783021450907447459840000 * 134257707834265398570647552 := rfl
  have hBridge77 : ((q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.hi)) = N3.frac (-10196421146963117199393005285977899) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749597856445755362726861864960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1019338483296 : Int) * 2749597856445755362726861864960000 ≤ (-2549105291710258485221094518623987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2587382695896030721417273659097088 rfl
  have hInt80 : (-2549105291710258485221094518623987 : Int) * 1099511627776 < ((-1019338483296 : Int)+1) * 2749597856445755362726861864960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162215160549724641309588205862911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.lo))) = N3.frac (-1019338483296) 1099511627776 := root129_rdn_cert (-1019338483296 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1019338481307 : Int)-1) * 10998391425783021450907447459840000 < (-10196421146963117199393005285977899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547969559918571045975803220197375 rfl
  have hInt84 : (-10196421146963117199393005285977899 : Int) * 1099511627776 ≤ (-1019338481307 : Int) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9450421865864450404931644239642624 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.hi))) = N3.frac (-1019338481307) 1099511627776 := root129_rup_cert (-1019338481307 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P08.g.lo = N3.frac (-31854327603) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1019338483296 : Int) * 34359738368 = (-31854327603 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.lo))) = q11EdgeS000G022082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P08.g.hi = N3.frac (-1019338481307) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1019338481307 : Int) * 1099511627776 = (-1019338481307 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P08AtanValue.hi))) = q11EdgeS000G022082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P08.l.lo = N3.frac (79845051331) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79845051331 : Int) * 549755813888 = (79845051331 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.lo) = q11EdgeS000G022082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P08.l.hi = N3.frac (319380208763) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319380208763 : Int) * 2199023255552 = (319380208763 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P08LogValue.hi) = q11EdgeS000G022082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P08.a.lo = N3.frac (844765558239) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844765558239 : Int) * 549755813888 = (844765558239 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G022082P08AtanValue.lo = q11EdgeS000G022082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P08.a.hi = N3.frac (26398923695) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26398923695 : Int) * 17179869184 = (26398923695 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS000G022082P08AtanValue.hi = q11EdgeS000G022082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P08_exact : edge (q11EdgeS000G022082X - pinnedEdge 8) q11EdgeS000G022082Y = q11EdgeS000G022082P08 := by
  rw [q11EdgeS000G022082P08U_exact]
  exact q11EdgeS000G022082P08AtU_exact

end Li2Lean.P0.Q11Data
end
