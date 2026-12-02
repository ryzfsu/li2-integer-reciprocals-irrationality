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
def q11EdgeS000G022082P02U : Rat := ((9531031614950323024741 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082P02LogArgument : Rat := ((90879615537208177976462764175300883298117081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082P02AtanArgument : Rat := ((9531031614950323024741 : Rat) / 197615515650000000000)
theorem q11EdgeS000G022082P02U_exact : q11EdgeS000G022082X - pinnedEdge 2 = q11EdgeS000G022082P02U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (16 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (9531031614950323024741 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 2) = N3.frac (9531031614950323024741) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P02U = N3.frac (9531031614950323024741) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531031614950323024741 : Int) * 5001489364887230045000 = (9531031614950323024741 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 2) = q11EdgeS000G022082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P02LogArgument_exact : q11EdgeS000G022082P02U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P02LogArgument := by
  have hBridge1 : q11EdgeS000G022082P02U = N3.frac (9531031614950323024741) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531031614950323024741 : Int) * (9531031614950323024741 : Int) * (25014895867080067763764659912750702025000000 : Int) = (90840563645182562581540264175300883298117081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082P02U * q11EdgeS000G022082P02U) = N3.frac (90840563645182562581540264175300883298117081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02U ^ 2) = (q11EdgeS000G022082P02U * q11EdgeS000G022082P02U) := pow_two q11EdgeS000G022082P02U
  have hBridge8 : (q11EdgeS000G022082P02U ^ 2) = N3.frac (90840563645182562581540264175300883298117081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90840563645182562581540264175300883298117081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (90879615537208177976462764175300883298117081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P02U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (90879615537208177976462764175300883298117081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P02LogArgument = N3.frac (90879615537208177976462764175300883298117081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90879615537208177976462764175300883298117081 : Int) * 25014895867080067763764659912750702025000000 = (90879615537208177976462764175300883298117081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082P02U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P02AtanArgument_exact : q11EdgeS000G022082P02U / q11EdgeS000G022082Y = q11EdgeS000G022082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P02U = N3.frac (9531031614950323024741) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531031614950323024741 : Int) * 1000297872977446009 * (197615515650000000000 : Int) = (9531031614950323024741 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P02U / q11EdgeS000G022082Y) = N3.frac (9531031614950323024741) (197615515650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P02AtanArgument = N3.frac (9531031614950323024741) (197615515650000000000) := rfl
  have hInt10 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531031614950323024741 : Int) * 197615515650000000000 = (9531031614950323024741 : Int) * 197615515650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P02U / q11EdgeS000G022082Y) = q11EdgeS000G022082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P02LogK : Int := 2
def q11EdgeS000G022082P02LogDown : Rat := ((499318458799 : Rat) / 549755813888)
def q11EdgeS000G022082P02LogUp : Rat := ((998636917599 : Rat) / 1099511627776)
def q11EdgeS000G022082P02LogY : Rat := ((-50437355089 : Rat) / 1049074272687)
theorem q11EdgeS000G022082P02LogK_exact : logRed q11EdgeS000G022082P02LogArgument = q11EdgeS000G022082P02LogK := by
  have hBridge1 : q11EdgeS000G022082P02LogArgument = N3.frac (90879615537208177976462764175300883298117081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1667675353527819854411417792059475988142679 : Int) * 90879615537208177976462764175300883298117081 + (6058697816485333438534253653609518893359083 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P02LogArgument.num = (90879615537208177976462764175300883298117081 : Int) ∧ q11EdgeS000G022082P02LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (-1667675353527819854411417792059475988142679) (6058697816485333438534253653609518893359083) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90879615537208177976462764175300883298117081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90879615537208177976462764175300883298117081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90879615537208177976462764175300883298117081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (90879615537208177976462764175300883298117081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (90879615537208177976462764175300883298117081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P02LogArgument / pow2z (2 : Int)) = N3.frac (90879615537208177976462764175300883298117081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (90879615537208177976462764175300883298117081 : Int) * 3 ≤ (4 : Int) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127599487261656550290846266078108582505648757 rfl
  have hBridge42 : (q11EdgeS000G022082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100059583468320271055058639651002808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100059583468320271055058639651002808099999999 rfl
  have hInt45 : (2 : Int) * 100059583468320271055058639651002808100000000 ≤ (90879615537208177976462764175300883298117081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72519679674983991819271013223897033694351243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90879615537208177976462764175300883298117081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G022082P02LogDown_exact : rdn (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK) = q11EdgeS000G022082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogArgument = N3.frac (90879615537208177976462764175300883298117081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90879615537208177976462764175300883298117081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (90879615537208177976462764175300883298117081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK) = N3.frac (90879615537208177976462764175300883298117081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100059583468320271055058639651002808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998636917598 : Int) * 100059583468320271055058639651002808100000000 ≤ (90879615537208177976462764175300883298117081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29670892396068406821025659057016262339641856 rfl
  have hInt18 : (90879615537208177976462764175300883298117081 : Int) * 1099511627776 < ((998636917598 : Int)+1) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70388691072251864234032980593986545760358143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK)) = N3.frac (998636917598) 1099511627776 := root129_rdn_cert (998636917598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P02LogDown = N3.frac (499318458799) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998636917598 : Int) * 549755813888 = (499318458799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK)) = q11EdgeS000G022082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P02LogUp_exact : rup (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK) = q11EdgeS000G022082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogArgument = N3.frac (90879615537208177976462764175300883298117081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90879615537208177976462764175300883298117081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (90879615537208177976462764175300883298117081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK) = N3.frac (90879615537208177976462764175300883298117081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100059583468320271055058639651002808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998636917599 : Int)-1) * 100059583468320271055058639651002808100000000 < (90879615537208177976462764175300883298117081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29670892396068406821025659057016262339641855 rfl
  have hInt18 : (90879615537208177976462764175300883298117081 : Int) * 1099511627776 ≤ (998636917599 : Int) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70388691072251864234032980593986545760358144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK)) = N3.frac (998636917599) 1099511627776 := root129_rup_cert (998636917599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P02LogUp = N3.frac (998636917599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998636917599 : Int) * 1099511627776 = (998636917599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P02LogArgument / pow2z q11EdgeS000G022082P02LogK)) = q11EdgeS000G022082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P02LogY_exact : logCoordinate q11EdgeS000G022082P02LogDown = q11EdgeS000G022082P02LogY := by
  have hBridge1 : q11EdgeS000G022082P02LogDown = N3.frac (499318458799) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499318458799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50437355089 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P02LogDown - (1 : Rat)) = N3.frac (-50437355089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499318458799 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049074272687 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P02LogDown + (1 : Rat)) = N3.frac (1049074272687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50437355089 : Int) * 549755813888 * (1049074272687 : Int) = (-50437355089 : Int) * 549755813888 * (1049074272687 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P02LogDown - (1 : Rat)) / (q11EdgeS000G022082P02LogDown + (1 : Rat))) = N3.frac (-50437355089) (1049074272687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P02LogDown = ((q11EdgeS000G022082P02LogDown - (1 : Rat)) / (q11EdgeS000G022082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P02LogDown = N3.frac (-50437355089) (1049074272687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt23 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50437355089 : Int) * 1049074272687 = (-50437355089 : Int) * 1049074272687 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P02LogDown = q11EdgeS000G022082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P02LogH0 : Rat := ((897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436 : Rat) / 896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805)
def q11EdgeS000G022082P02LogH1 : Rat := ((272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511 : Rat) / 815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845)
def q11EdgeS000G022082P02LogH2 : Rat := ((148358576146893985865459908535080270783838802050103242636061549823242976 : Rat) / 740567952703340955727829854529335188779774339108027339981159940332539005)
def q11EdgeS000G022082P02LogH3 : Rat := ((19260428982894914403957016663656134345915923835 : Rat) / 134580592801054048129053532624623590737986622329)
def q11EdgeS000G022082P02LogH4 : Rat := ((13612817583441866716028 : Rat) / 122284092179306448244441)
def q11EdgeS000G022082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P02LogP1 : Rat := ((2543926788373874197921 : Rat) / 1100556829613758034199969)
def q11EdgeS000G022082P02LogP2 : Rat := ((6471563504606214119006273531367071080722241 : Rat) / 1211225335209486433161481793621612316641879600961)
def q11EdgeS000G022082P02LogP3 : Rat := ((16463183762030460103183343269195906541456415202227930499260660961 : Rat) / 1333022314866013720310093738152803339803593810394449211966087892598570209)
def q11EdgeS000G022082P02LogP4 : Rat := ((41881134194151064352708520623355225234333240712201564047784328140908535968302192062081 : Rat) / 1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521)
def q11EdgeS000G022082P02LogP5 : Rat := ((106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601 : Rat) / 1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849)
def q11EdgeS000G022082P02LogP6 : Rat := ((271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521 : Rat) / 1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681)
theorem q11EdgeS000G022082P02LogH6_exact : hsum (q11EdgeS000G022082P02LogY ^ 2) 6 0 = q11EdgeS000G022082P02LogH6 := by
  have hBridge1 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt2 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge6 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge8 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P02LogH5_exact : hsum (q11EdgeS000G022082P02LogY ^ 2) 5 1 = q11EdgeS000G022082P02LogH5 := by
  have hBridge1 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt2 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge6 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge8 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2543926788373874197921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100556829613758034199969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH6)) = q11EdgeS000G022082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 5 0 q11EdgeS000G022082P02LogH6 q11EdgeS000G022082P02LogH5 q11EdgeS000G022082P02LogH6_exact hBridge32
theorem q11EdgeS000G022082P02LogH4_exact : hsum (q11EdgeS000G022082P02LogY ^ 2) 4 2 = q11EdgeS000G022082P02LogH4 := by
  have hBridge1 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt2 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge6 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge8 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogH4 = N3.frac (13612817583441866716028) (122284092179306448244441) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2543926788373874197921 : Int) * (1 : Int) * (1100556829613758034199969 : Int) = (231266071670352199811 : Int) * 1100556829613758034199969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH5) = N3.frac (231266071670352199811) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122284092179306448244441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1100556829613758034199969 + (231266071670352199811 : Int) * 9) * (122284092179306448244441 : Int) = (13612817583441866716028 : Int) * 9 * 1100556829613758034199969 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH5)) = N3.frac (13612817583441866716028) (122284092179306448244441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122284092179306448244441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122284092179306448244441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13612817583441866716028 : Int) * 122284092179306448244441 = (13612817583441866716028 : Int) * 122284092179306448244441 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH5)) = q11EdgeS000G022082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 4 1 q11EdgeS000G022082P02LogH5 q11EdgeS000G022082P02LogH4 q11EdgeS000G022082P02LogH5_exact hBridge32
theorem q11EdgeS000G022082P02LogH3_exact : hsum (q11EdgeS000G022082P02LogY ^ 2) 3 3 = q11EdgeS000G022082P02LogH3 := by
  have hBridge1 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt2 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge6 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge8 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogH3 = N3.frac (19260428982894914403957016663656134345915923835) (134580592801054048129053532624623590737986622329) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P02LogH4 = N3.frac (13612817583441866716028) (122284092179306448244441) := rfl
  have hInt19 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122284092179306448244441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134580592801054048129053532624623590737986622329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2543926788373874197921 : Int) * (13612817583441866716028 : Int) * (134580592801054048129053532624623590737986622329 : Int) = (34630011315764671235083431567049954774977788 : Int) * 1100556829613758034199969 * 122284092179306448244441 := rfl
  have hBridge23 : ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH4) = N3.frac (34630011315764671235083431567049954774977788) (134580592801054048129053532624623590737986622329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134580592801054048129053532624623590737986622329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134580592801054048129053532624623590737986622329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134580592801054048129053532624623590737986622329 + (34630011315764671235083431567049954774977788 : Int) * 7) * (134580592801054048129053532624623590737986622329 : Int) = (19260428982894914403957016663656134345915923835 : Int) * 7 * 134580592801054048129053532624623590737986622329 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH4)) = N3.frac (19260428982894914403957016663656134345915923835) (134580592801054048129053532624623590737986622329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134580592801054048129053532624623590737986622329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134580592801054048129053532624623590737986622329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19260428982894914403957016663656134345915923835 : Int) * 134580592801054048129053532624623590737986622329 = (19260428982894914403957016663656134345915923835 : Int) * 134580592801054048129053532624623590737986622329 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH4)) = q11EdgeS000G022082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 3 2 q11EdgeS000G022082P02LogH4 q11EdgeS000G022082P02LogH3 q11EdgeS000G022082P02LogH4_exact hBridge32
theorem q11EdgeS000G022082P02LogH2_exact : hsum (q11EdgeS000G022082P02LogY ^ 2) 2 4 = q11EdgeS000G022082P02LogH2 := by
  have hBridge1 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt2 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge6 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge8 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogH2 = N3.frac (148358576146893985865459908535080270783838802050103242636061549823242976) (740567952703340955727829854529335188779774339108027339981159940332539005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P02LogH3 = N3.frac (19260428982894914403957016663656134345915923835) (134580592801054048129053532624623590737986622329) := rfl
  have hInt19 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134580592801054048129053532624623590737986622329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148113590540668191145565970905867037755954867821605467996231988066507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2543926788373874197921 : Int) * (19260428982894914403957016663656134345915923835 : Int) * (148113590540668191145565970905867037755954867821605467996231988066507801 : Int) = (48997121245158943978787525842646605576786845699554927965912351347035 : Int) * 1100556829613758034199969 * 134580592801054048129053532624623590737986622329 := rfl
  have hBridge23 : ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH3) = N3.frac (48997121245158943978787525842646605576786845699554927965912351347035) (148113590540668191145565970905867037755954867821605467996231988066507801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148113590540668191145565970905867037755954867821605467996231988066507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (740567952703340955727829854529335188779774339108027339981159940332539005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148113590540668191145565970905867037755954867821605467996231988066507801 + (48997121245158943978787525842646605576786845699554927965912351347035 : Int) * 5) * (740567952703340955727829854529335188779774339108027339981159940332539005 : Int) = (148358576146893985865459908535080270783838802050103242636061549823242976 : Int) * 5 * 148113590540668191145565970905867037755954867821605467996231988066507801 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH3)) = N3.frac (148358576146893985865459908535080270783838802050103242636061549823242976) (740567952703340955727829854529335188779774339108027339981159940332539005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (740567952703340955727829854529335188779774339108027339981159940332539005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740567952703340955727829854529335188779774339108027339981159940332539005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148358576146893985865459908535080270783838802050103242636061549823242976 : Int) * 740567952703340955727829854529335188779774339108027339981159940332539005 = (148358576146893985865459908535080270783838802050103242636061549823242976 : Int) * 740567952703340955727829854529335188779774339108027339981159940332539005 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH3)) = q11EdgeS000G022082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 2 3 q11EdgeS000G022082P02LogH3 q11EdgeS000G022082P02LogH2 q11EdgeS000G022082P02LogH3_exact hBridge32
theorem q11EdgeS000G022082P02LogH1_exact : hsum (q11EdgeS000G022082P02LogY ^ 2) 1 5 = q11EdgeS000G022082P02LogH1 := by
  have hBridge1 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt2 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge6 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge8 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogH1 = N3.frac (272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511) (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P02LogH2 = N3.frac (148358576146893985865459908535080270783838802050103242636061549823242976) (740567952703340955727829854529335188779774339108027339981159940332539005) := rfl
  have hInt19 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (740567952703340955727829854529335188779774339108027339981159940332539005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2543926788373874197921 : Int) * (148358576146893985865459908535080270783838802050103242636061549823242976 : Int) * (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) = (377413356145088877300858416903288072898636444339746179193380551707943233329794234975097052896 : Int) * 1100556829613758034199969 * 740567952703340955727829854529335188779774339108027339981159940332539005 := rfl
  have hBridge23 : ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH2) = N3.frac (377413356145088877300858416903288072898636444339746179193380551707943233329794234975097052896) (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 + (377413356145088877300858416903288072898636444339746179193380551707943233329794234975097052896 : Int) * 3) * (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) = (272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511 : Int) * 3 * 815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH2)) = N3.frac (272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511) (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511 : Int) * 815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 = (272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511 : Int) * 815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH2)) = q11EdgeS000G022082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 1 4 q11EdgeS000G022082P02LogH2 q11EdgeS000G022082P02LogH1 q11EdgeS000G022082P02LogH2_exact hBridge32
theorem q11EdgeS000G022082P02LogH0_exact : hsum (q11EdgeS000G022082P02LogY ^ 2) 0 6 = q11EdgeS000G022082P02LogH0 := by
  have hBridge1 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt2 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge6 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge8 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P02LogH0 = N3.frac (897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436) (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P02LogH1 = N3.frac (272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511) (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845) := rfl
  have hInt19 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2543926788373874197921 : Int) * (272056452736391899138750183385458188412883301430063427324081771317170534576117848583466317816511 : Int) * (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) = (692091698066078142741311687292201770661114875393765501613962211723187514851490497366228678150259597192235322175673631 : Int) * 1100556829613758034199969 * 815037118140740430784347974905664701019953994957171043434665172296387774028364163045473662290845 := rfl
  have hBridge23 : ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH1) = N3.frac (692091698066078142741311687292201770661114875393765501613962211723187514851490497366228678150259597192235322175673631) (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 + (692091698066078142741311687292201770661114875393765501613962211723187514851490497366228678150259597192235322175673631 : Int) * 1) * (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) = (897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436 : Int) * 1 * 896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH1)) = N3.frac (897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436) (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436 : Int) * 896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 = (897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436 : Int) * 896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P02LogY ^ 2) * q11EdgeS000G022082P02LogH1)) = q11EdgeS000G022082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 0 5 q11EdgeS000G022082P02LogH1 q11EdgeS000G022082P02LogH0 q11EdgeS000G022082P02LogH1_exact hBridge32
theorem q11EdgeS000G022082P02LogP0_exact : (q11EdgeS000G022082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P02LogP0 := by
  have hBridge1 : q11EdgeS000G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P02LogP1_exact : (q11EdgeS000G022082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P02LogP1 := by
  have hBridge1 : q11EdgeS000G022082P02LogP1 = N3.frac (2543926788373874197921) (1100556829613758034199969) := rfl
  have hBridge2 : q11EdgeS000G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt4 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge8 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge10 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2543926788373874197921 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1 * 1100556829613758034199969 := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogP0 * (q11EdgeS000G022082P02LogY ^ 2)) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2543926788373874197921 : Int) * 1100556829613758034199969 = (2543926788373874197921 : Int) * 1100556829613758034199969 := rfl
  have hBridge19 : (q11EdgeS000G022082P02LogP0 * (q11EdgeS000G022082P02LogY ^ 2)) = q11EdgeS000G022082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 0 q11EdgeS000G022082P02LogP0 q11EdgeS000G022082P02LogP1 q11EdgeS000G022082P02LogP0_exact hBridge19
theorem q11EdgeS000G022082P02LogP2_exact : (q11EdgeS000G022082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P02LogP2 := by
  have hBridge1 : q11EdgeS000G022082P02LogP2 = N3.frac (6471563504606214119006273531367071080722241) (1211225335209486433161481793621612316641879600961) := rfl
  have hBridge2 : q11EdgeS000G022082P02LogP1 = N3.frac (2543926788373874197921) (1100556829613758034199969) := rfl
  have hBridge3 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt4 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge8 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge10 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge9.trans hBridge8
  have hInt11 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1211225335209486433161481793621612316641879600961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2543926788373874197921 : Int) * (2543926788373874197921 : Int) * (1211225335209486433161481793621612316641879600961 : Int) = (6471563504606214119006273531367071080722241 : Int) * 1100556829613758034199969 * 1100556829613758034199969 := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogP1 * (q11EdgeS000G022082P02LogY ^ 2)) = N3.frac (6471563504606214119006273531367071080722241) (1211225335209486433161481793621612316641879600961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1211225335209486433161481793621612316641879600961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1211225335209486433161481793621612316641879600961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6471563504606214119006273531367071080722241 : Int) * 1211225335209486433161481793621612316641879600961 = (6471563504606214119006273531367071080722241 : Int) * 1211225335209486433161481793621612316641879600961 := rfl
  have hBridge19 : (q11EdgeS000G022082P02LogP1 * (q11EdgeS000G022082P02LogY ^ 2)) = q11EdgeS000G022082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 1 q11EdgeS000G022082P02LogP1 q11EdgeS000G022082P02LogP2 q11EdgeS000G022082P02LogP1_exact hBridge19
theorem q11EdgeS000G022082P02LogP3_exact : (q11EdgeS000G022082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P02LogP3 := by
  have hBridge1 : q11EdgeS000G022082P02LogP3 = N3.frac (16463183762030460103183343269195906541456415202227930499260660961) (1333022314866013720310093738152803339803593810394449211966087892598570209) := rfl
  have hBridge2 : q11EdgeS000G022082P02LogP2 = N3.frac (6471563504606214119006273531367071080722241) (1211225335209486433161481793621612316641879600961) := rfl
  have hBridge3 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt4 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge8 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge10 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge9.trans hBridge8
  have hInt11 : (1211225335209486433161481793621612316641879600961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1333022314866013720310093738152803339803593810394449211966087892598570209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6471563504606214119006273531367071080722241 : Int) * (2543926788373874197921 : Int) * (1333022314866013720310093738152803339803593810394449211966087892598570209 : Int) = (16463183762030460103183343269195906541456415202227930499260660961 : Int) * 1211225335209486433161481793621612316641879600961 * 1100556829613758034199969 := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogP2 * (q11EdgeS000G022082P02LogY ^ 2)) = N3.frac (16463183762030460103183343269195906541456415202227930499260660961) (1333022314866013720310093738152803339803593810394449211966087892598570209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1333022314866013720310093738152803339803593810394449211966087892598570209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1333022314866013720310093738152803339803593810394449211966087892598570209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16463183762030460103183343269195906541456415202227930499260660961 : Int) * 1333022314866013720310093738152803339803593810394449211966087892598570209 = (16463183762030460103183343269195906541456415202227930499260660961 : Int) * 1333022314866013720310093738152803339803593810394449211966087892598570209 := rfl
  have hBridge19 : (q11EdgeS000G022082P02LogP2 * (q11EdgeS000G022082P02LogY ^ 2)) = q11EdgeS000G022082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 2 q11EdgeS000G022082P02LogP2 q11EdgeS000G022082P02LogP3 q11EdgeS000G022082P02LogP2_exact hBridge19
theorem q11EdgeS000G022082P02LogP4_exact : (q11EdgeS000G022082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P02LogP4 := by
  have hBridge1 : q11EdgeS000G022082P02LogP4 = N3.frac (41881134194151064352708520623355225234333240712201564047784328140908535968302192062081) (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521) := rfl
  have hBridge2 : q11EdgeS000G022082P02LogP3 = N3.frac (16463183762030460103183343269195906541456415202227930499260660961) (1333022314866013720310093738152803339803593810394449211966087892598570209) := rfl
  have hBridge3 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt4 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge8 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge10 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge9.trans hBridge8
  have hInt11 : (1333022314866013720310093738152803339803593810394449211966087892598570209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16463183762030460103183343269195906541456415202227930499260660961 : Int) * (2543926788373874197921 : Int) * (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 : Int) = (41881134194151064352708520623355225234333240712201564047784328140908535968302192062081 : Int) * 1333022314866013720310093738152803339803593810394449211966087892598570209 * 1100556829613758034199969 := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogP3 * (q11EdgeS000G022082P02LogY ^ 2)) = N3.frac (41881134194151064352708520623355225234333240712201564047784328140908535968302192062081) (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41881134194151064352708520623355225234333240712201564047784328140908535968302192062081 : Int) * 1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 = (41881134194151064352708520623355225234333240712201564047784328140908535968302192062081 : Int) * 1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 := rfl
  have hBridge19 : (q11EdgeS000G022082P02LogP3 * (q11EdgeS000G022082P02LogY ^ 2)) = q11EdgeS000G022082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 3 q11EdgeS000G022082P02LogP3 q11EdgeS000G022082P02LogP4 q11EdgeS000G022082P02LogP3_exact hBridge19
theorem q11EdgeS000G022082P02LogP5_exact : (q11EdgeS000G022082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P02LogP5 := by
  have hBridge1 : q11EdgeS000G022082P02LogP5 = N3.frac (106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601) (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849) := rfl
  have hBridge2 : q11EdgeS000G022082P02LogP4 = N3.frac (41881134194151064352708520623355225234333240712201564047784328140908535968302192062081) (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521) := rfl
  have hBridge3 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt4 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge8 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge10 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge9.trans hBridge8
  have hInt11 : (1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41881134194151064352708520623355225234333240712201564047784328140908535968302192062081 : Int) * (2543926788373874197921 : Int) * (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 : Int) = (106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601 : Int) * 1467066812653332775411826354830196461835917190922907878182397310133497993251055493481852592123521 * 1100556829613758034199969 := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogP4 * (q11EdgeS000G022082P02LogY ^ 2)) = N3.frac (106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601) (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601 : Int) * 1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 = (106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601 : Int) * 1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 := rfl
  have hBridge19 : (q11EdgeS000G022082P02LogP4 * (q11EdgeS000G022082P02LogY ^ 2)) = q11EdgeS000G022082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 4 q11EdgeS000G022082P02LogP4 q11EdgeS000G022082P02LogP5 q11EdgeS000G022082P02LogP4_exact hBridge19
theorem q11EdgeS000G022082P02LogP6_exact : (q11EdgeS000G022082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P02LogP6 := by
  have hBridge1 : q11EdgeS000G022082P02LogP6 = N3.frac (271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521) (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681) := rfl
  have hBridge2 : q11EdgeS000G022082P02LogP5 = N3.frac (106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601) (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849) := rfl
  have hBridge3 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hInt4 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge8 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge10 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge9.trans hBridge8
  have hInt11 : (1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106542539203981960980427081843981169105353330140972396879159246960686539108501513219220176063184626913133601 : Int) * (2543926788373874197921 : Int) * (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 : Int) = (271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521 : Int) * 1614590400165313038563132513414550237141451830547911199836050576886654750096924848400216406149634625670517715112062370849 * 1100556829613758034199969 := rfl
  have hBridge15 : (q11EdgeS000G022082P02LogP5 * (q11EdgeS000G022082P02LogY ^ 2)) = N3.frac (271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521) (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521 : Int) * 1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 = (271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521 : Int) * 1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 := rfl
  have hBridge19 : (q11EdgeS000G022082P02LogP5 * (q11EdgeS000G022082P02LogY ^ 2)) = q11EdgeS000G022082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02LogY ^ 2) 5 q11EdgeS000G022082P02LogP5 q11EdgeS000G022082P02LogP6 q11EdgeS000G022082P02LogP5_exact hBridge19
def q11EdgeS000G022082P02LogPositive : QI := ⟨((44326269847 : Rat) / 34359738368), ((709220317553 : Rat) / 549755813888)⟩
theorem q11EdgeS000G022082P02LogPositive_exact : logPos q11EdgeS000G022082P02LogArgument q11EdgeS000G022082P02LogK = q11EdgeS000G022082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P02LogArgument q11EdgeS000G022082P02LogK q11EdgeS000G022082P02LogDown q11EdgeS000G022082P02LogUp q11EdgeS000G022082P02LogY q11EdgeS000G022082P02LogH0 q11EdgeS000G022082P02LogP6 q11EdgeS000G022082P02LogPositive
    q11EdgeS000G022082P02LogDown_exact q11EdgeS000G022082P02LogUp_exact q11EdgeS000G022082P02LogY_exact q11EdgeS000G022082P02LogH0_exact q11EdgeS000G022082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P02LogDown = N3.frac (499318458799) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082P02LogUp = N3.frac (998636917599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P02LogY = N3.frac (-50437355089) (1049074272687) := rfl
  have hBridge7 : q11EdgeS000G022082P02LogH0 = N3.frac (897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436) (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805) := rfl
  have hBridge8 : q11EdgeS000G022082P02LogP6 = N3.frac (271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521) (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499318458799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499318458798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049074272687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049074272686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50437355089 : Int) * 1 < (0 : Int) * 1049074272687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50437355088 rfl
  have hBridge16 : q11EdgeS000G022082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082P02LogY) = N3.frac (50437355089) (1049074272687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50437355089) (1049074272687))
  have hInt18 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50437355089 : Int) * (897686758456573321788926041362042333515912131846455543188308727148753604235365295164153120983502829414146521495543657436 : Int) * (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 : Int) = (-45276945794967562217232323456136430381792226025662663457841102464559300060587693723821685507012509118197501944544906781201307291804 : Int) * 1049074272687 * 896994666758507243646184729674750131745251016971061777686694764937030416720513804666786892305352569816954286173367983805 := rfl
  have hBridge22 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0) = N3.frac (-45276945794967562217232323456136430381792226025662663457841102464559300060587693723821685507012509118197501944544906781201307291804) (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45276945794967562217232323456136430381792226025662663457841102464559300060587693723821685507012509118197501944544906781201307291804 : Int) * (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 : Int) = (-90553891589935124434464646912272860763584452051325326915682204929118600121175387447643371014025018236395003889089813562402614583608 : Int) * 1 * 941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) = N3.frac (-90553891589935124434464646912272860763584452051325326915682204929118600121175387447643371014025018236395003889089813562402614583608) (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1864150946774508663221522258565748539976401606824090156691570356248646704838380356391757964761594476588988203441395939458076583586979012346278070475277860847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50437355089 : Int) * (271036419582383413196234650654482026659111412011319338243223176003394616727383674845602724004262474960829872410889043214589443521 : Int) * (1864150946774508663221522258565748539976401606824090156691570356248646704838380356391757964761594476588988203441395939458076583586979012346278070475277860847 : Int) = (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369 : Int) * 1049074272687 * 1776948491930745823556999668544049250772818277201219934458875244702788223298993311872345258987814814759235107523255913561856725211905151102303681 := rfl
  have hBridge32 : ((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) = N3.frac (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369) (1864150946774508663221522258565748539976401606824090156691570356248646704838380356391757964761594476588988203441395939458076583586979012346278070475277860847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049074272687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50437355089 : Int) * (-50437355089 : Int) * (1100556829613758034199969 : Int) = (2543926788373874197921 : Int) * 1049074272687 * 1049074272687 := rfl
  have hBridge37 : (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) = N3.frac (2543926788373874197921) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082P02LogY ^ 2) = (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogY) := pow_two q11EdgeS000G022082P02LogY
  have hBridge39 : (q11EdgeS000G022082P02LogY ^ 2) = N3.frac (2543926788373874197921) (1100556829613758034199969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100556829613758034199969 - (2543926788373874197921 : Int) * 1) * (1100556829613758034199969 : Int) = (1098012902825384160002048 : Int) * 1 * 1100556829613758034199969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2)) = N3.frac (1098012902825384160002048) (1100556829613758034199969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1864150946774508663221522258565748539976401606824090156691570356248646704838380356391757964761594476588988203441395939458076583586979012346278070475277860847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100556829613758034199969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1859841979346868877665190572681092554930401155810726546498920400611647262049456756543402690051409950552496324958335456251240691082386523751621715071676186624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098012902825384160002048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369 : Int) * 1100556829613758034199969 * (1859841979346868877665190572681092554930401155810726546498920400611647262049456756543402690051409950552496324958335456251240691082386523751621715071676186624 : Int) = (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369 : Int) * 1864150946774508663221522258565748539976401606824090156691570356248646704838380356391757964761594476588988203441395939458076583586979012346278070475277860847 * (1098012902825384160002048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))) = N3.frac (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369) (1859841979346868877665190572681092554930401155810726546498920400611647262049456756543402690051409950552496324958335456251240691082386523751621715071676186624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1859841979346868877665190572681092554930401155810726546498920400611647262049456756543402690051409950552496324958335456251240691082386523751621715071676186624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369 : Int) * (929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 : Int) = (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369 : Int) * 1 * 1859841979346868877665190572681092554930401155810726546498920400611647262049456756543402690051409950552496324958335456251240691082386523751621715071676186624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2)))) = N3.frac (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369) (929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G022082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G022082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G022082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998636917599 : Int) * 549755813888 - (499318458799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G022082P02LogUp - q11EdgeS000G022082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998636917598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499318458799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998636917598 : Int) = (1 : Int) * 1099511627776 * (499318458799 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082P02LogUp - q11EdgeS000G022082P02LogDown) / q11EdgeS000G022082P02LogDown) = N3.frac (1) (998636917598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-90553891589935124434464646912272860763584452051325326915682204929118600121175387447643371014025018236395003889089813562402614583608 : Int) * 929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 - (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369 : Int) * 941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035) * (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) = (-447432036150599203077818090391956977787382620775791236696667033887097612778768700545308346491204166340095432056182888541490839272646306676759718415699673173 : Int) * 941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 * 929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) = N3.frac (-447432036150599203077818090391956977787382620775791236696667033887097612778768700545308346491204166340095432056182888541490839272646306676759718415699673173) (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-447432036150599203077818090391956977787382620775791236696667033887097612778768700545308346491204166340095432056182888541490839272646306676759718415699673173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560) * (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 : Int) = (572041424294085672550171102911212732296806302642777450660659716376270234139199568473476599700338786913037336155523055108458144833736868348767997372841240357554080472949179 : Int) * 4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) + ((q11EdgeS000G022082P02LogK : Rat) * L2.lo)) = N3.frac (572041424294085672550171102911212732296806302642777450660659716376270234139199568473476599700338786913037336155523055108458144833736868348767997372841240357554080472949179) (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-90553891589935124434464646912272860763584452051325326915682204929118600121175387447643371014025018236395003889089813562402614583608 : Int) * 929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 + (13670360136527865300322295512825976227973966644827093150345944775957558153270109518129381840828650399157347640906575182793713788219587428369 : Int) * 941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035) * (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) = (-447432036150599066374216725113303974564427492516028956957000585616166109319320940969726813790108985046277023769678896968014430206894478739621836219825389483 : Int) * 941014027633798922497942347245984200529106640595163728152814595883285613774669543383752645430462743897827706488853277999441969834035 * 929920989673434438832595286340546277465200577905363273249460200305823631024728378271701345025704975276248162479167728125620345541193261875810857535838093312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) = N3.frac (-447432036150599066374216725113303974564427492516028956957000585616166109319320940969726813790108985046277023769678896968014430206894478739621836219825389483) (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998636917598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-447432036150599066374216725113303974564427492516028956957000585616166109319320940969726813790108985046277023769678896968014430206894478739621836219825389483 : Int) * 998636917598 + (1 : Int) * 4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560) * (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) = (-447432036145943114980440128668207231002387838080515744764095127991380706616340907498020518082158362696338349600758789181350646993076879238798413518452686763 : Int) * 4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 * 998636917598 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) + ((q11EdgeS000G022082P02LogUp - q11EdgeS000G022082P02LogDown) / q11EdgeS000G022082P02LogDown)) = N3.frac (-447432036145943114980440128668207231002387838080515744764095127991380706616340907498020518082158362696338349600758789181350646993076879238798413518452686763) (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-447432036145943114980440128668207231002387838080515744764095127991380706616340907498020518082158362696338349600758789181350646993076879238798413518452686763 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560) * (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 : Int) = (572041424294529711714397365158344470117748297839947799276995004583779326364743772713354878882705452507755706202680452294060587947479802072143080185404079772985876410998341 : Int) * 4649604948367172194162976431702731387326002889526816366247301001529118155123641891358506725128524876381240812395838640628101727705966309379054287679190466560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) + ((q11EdgeS000G022082P02LogUp - q11EdgeS000G022082P02LogDown) / q11EdgeS000G022082P02LogDown)) + ((q11EdgeS000G022082P02LogK : Rat) * L2.hi)) = N3.frac (572041424294529711714397365158344470117748297839947799276995004583779326364743772713354878882705452507755706202680452294060587947479802072143080185404079772985876410998341) (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418440635104 : Int) * 443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 ≤ (572041424294085672550171102911212732296806302642777450660659716376270234139199568473476599700338786913037336155523055108458144833736868348767997372841240357554080472949179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112261670768222189894776297394260821522652350982272946998306457416383728384820718306308826580611329681847856016364995855202605504575582759494169565727278763247737612795904 rfl
  have hInt115 : (572041424294085672550171102911212732296806302642777450660659716376270234139199568473476599700338786913037336155523055108458144833736868348767997372841240357554080472949179 : Int) * 1099511627776 < ((1418440635104 : Int)+1) * 443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331159211301095837044899647096432403129256799096196936562570484410352545869371814362616146442662603383684905785911485833115811825781616850172110005728721236752262387204095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) + ((q11EdgeS000G022082P02LogK : Rat) * L2.lo))) = N3.frac (1418440635104) 1099511627776 := root129_rdn_cert (1418440635104 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418440635106 : Int)-1) * 443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 < (572041424294529711714397365158344470117748297839947799276995004583779326364743772713354878882705452507755706202680452294060587947479802072143080185404079772985876410998341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157067012953616353867172991519163957788687277212005104265848774817861985361795701547130697687587555455866755435191933360819162380040186989595757944177524514746702145519615 rfl
  have hInt119 : (572041424294529711714397365158344470117748297839947799276995004583779326364743772713354878882705452507755706202680452294060587947479802072143080185404079772985876410998341 : Int) * 1099511627776 ≤ (1418440635106 : Int) * 443420882069318026939675944490693224651909150078469883560876941826736274254192532668924973023273933065532761802276481688318417330357199609666279571456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286353869115701673072502952971529266863221872866464779295028167008874288892396831121794275335686377609666006367084548327499254950317012620070521627278475485253297854480384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) + ((q11EdgeS000G022082P02LogUp - q11EdgeS000G022082P02LogDown) / q11EdgeS000G022082P02LogDown)) + ((q11EdgeS000G022082P02LogK : Rat) * L2.hi))) = N3.frac (1418440635106) 1099511627776 := root129_rup_cert (1418440635106 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082P02LogPositive.lo = N3.frac (44326269847) (34359738368) := rfl
  have hBridge122 : q11EdgeS000G022082P02LogPositive.hi = N3.frac (709220317553) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418440635104 : Int) * 34359738368 = (44326269847 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) + ((q11EdgeS000G022082P02LogK : Rat) * L2.lo))) = q11EdgeS000G022082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418440635106 : Int) * 549755813888 = (709220317553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082P02LogY * q11EdgeS000G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P02LogY) * q11EdgeS000G022082P02LogP6) / ((1 : Rat) - (q11EdgeS000G022082P02LogY ^ 2))))) + ((q11EdgeS000G022082P02LogUp - q11EdgeS000G022082P02LogDown) / q11EdgeS000G022082P02LogDown)) + ((q11EdgeS000G022082P02LogK : Rat) * L2.hi))) = q11EdgeS000G022082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082P02LogValue : QI := ⟨((44326269847 : Rat) / 34359738368), ((709220317553 : Rat) / 549755813888)⟩
theorem q11EdgeS000G022082P02LogValue_exact : logI q11EdgeS000G022082P02LogArgument = q11EdgeS000G022082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P02LogArgument q11EdgeS000G022082P02LogK q11EdgeS000G022082P02LogPositive q11EdgeS000G022082P02LogValue q11EdgeS000G022082P02LogK_exact q11EdgeS000G022082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P02LogArgument = N3.frac (90879615537208177976462764175300883298117081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (90879615537208177976462764175300883298117081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90879615537208177976462764175300883298117080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P02LogPositive.lo = N3.frac (44326269847) (34359738368) := rfl
  have hBridge10 : q11EdgeS000G022082P02LogPositive.hi = N3.frac (709220317553) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G022082P02LogValue.lo = N3.frac (44326269847) (34359738368) := rfl
  have hBridge12 : q11EdgeS000G022082P02LogValue.hi = N3.frac (709220317553) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (44326269847 : Int) * 34359738368 = (44326269847 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS000G022082P02LogPositive.lo = q11EdgeS000G022082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709220317553 : Int) * 549755813888 = (709220317553 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G022082P02LogPositive.hi = q11EdgeS000G022082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P02AtanMagnitude : Rat := ((9531031614950323024741 : Rat) / 197615515650000000000)
def q11EdgeS000G022082P02AtanReduced : Rat := ((197615515650000000000 : Rat) / 9531031614950323024741)
def q11EdgeS000G022082P02AtanRatio : Rat := ((197615515650000000000 : Rat) / 9531031614950323024741)
def q11EdgeS000G022082P02AtanDown : Rat := ((11398585487 : Rat) / 549755813888)
def q11EdgeS000G022082P02AtanUp : Rat := ((22797170975 : Rat) / 1099511627776)
def q11EdgeS000G022082P02AtanIndex : Nat := 0
theorem q11EdgeS000G022082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P02AtanArgument = q11EdgeS000G022082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P02AtanArgument = N3.frac (9531031614950323024741) (197615515650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (0 : Int) * 197615515650000000000 ≤ (9531031614950323024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531031614950323024741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P02AtanMagnitude = N3.frac (9531031614950323024741) (197615515650000000000) := rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531031614950323024741 : Int) * 197615515650000000000 = (9531031614950323024741 : Int) * 197615515650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082P02AtanArgument = q11EdgeS000G022082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P02AtanMagnitude = q11EdgeS000G022082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P02AtanMagnitude = N3.frac (9531031614950323024741) (197615515650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (1 : Int) * 197615515650000000000 < (9531031614950323024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9333416099300323024740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197615515650000000000 * (9531031614950323024741 : Int) = (197615515650000000000 : Int) * 1 * (9531031614950323024741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P02AtanMagnitude) = N3.frac (197615515650000000000) (9531031614950323024741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P02AtanReduced = N3.frac (197615515650000000000) (9531031614950323024741) := rfl
  have hInt14 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197615515650000000000 : Int) * 9531031614950323024741 = (197615515650000000000 : Int) * 9531031614950323024741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P02AtanMagnitude) = q11EdgeS000G022082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P02AtanIndex_exact : atIdx q11EdgeS000G022082P02AtanReduced = q11EdgeS000G022082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P02AtanReduced = N3.frac (197615515650000000000) (9531031614950323024741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531031614950323024741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531031614950323024740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197615515650000000000 : Int) * 8 < (1 : Int) * 9531031614950323024741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7950107489750323024740 rfl
  have hBridge13 : q11EdgeS000G022082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P02AtanIndex]
theorem q11EdgeS000G022082P02AtanRatio_exact : (q11EdgeS000G022082P02AtanReduced - (q11EdgeS000G022082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P02AtanReduced * ((q11EdgeS000G022082P02AtanIndex : Rat) / 4)) = q11EdgeS000G022082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P02AtanReduced = N3.frac (197615515650000000000) (9531031614950323024741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197615515650000000000 : Int) * 1 - (0 : Int) * 9531031614950323024741) * (9531031614950323024741 : Int) = (197615515650000000000 : Int) * 9531031614950323024741 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P02AtanReduced - ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (197615515650000000000) (9531031614950323024741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197615515650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531031614950323024741 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P02AtanReduced * ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P02AtanReduced * ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197615515650000000000 : Int) * 1 * (9531031614950323024741 : Int) = (197615515650000000000 : Int) * 9531031614950323024741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P02AtanReduced - ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P02AtanReduced * ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197615515650000000000) (9531031614950323024741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P02AtanRatio = N3.frac (197615515650000000000) (9531031614950323024741) := rfl
  have hInt35 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531031614950323024741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197615515650000000000 : Int) * 9531031614950323024741 = (197615515650000000000 : Int) * 9531031614950323024741 := rfl
  have hBridge38 : ((q11EdgeS000G022082P02AtanReduced - ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P02AtanReduced * ((q11EdgeS000G022082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P02AtanDown_exact : rdn q11EdgeS000G022082P02AtanRatio = q11EdgeS000G022082P02AtanDown := by
  have hBridge1 : q11EdgeS000G022082P02AtanRatio = N3.frac (197615515650000000000) (9531031614950323024741) := rfl
  have hInt2 : 0 < (9531031614950323024741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22797170974 : Int) * 9531031614950323024741 ≤ (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1503254182850590932266 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 < ((22797170974 : Int)+1) * 9531031614950323024741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8027777432099732092474 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P02AtanRatio) = N3.frac (22797170974) 1099511627776 := root129_rdn_cert (22797170974 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22797170974 : Int) * 549755813888 = (11398585487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P02AtanRatio) = q11EdgeS000G022082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P02AtanUp_exact : rup q11EdgeS000G022082P02AtanRatio = q11EdgeS000G022082P02AtanUp := by
  have hBridge1 : q11EdgeS000G022082P02AtanRatio = N3.frac (197615515650000000000) (9531031614950323024741) := rfl
  have hInt2 : 0 < (9531031614950323024741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22797170975 : Int)-1) * 9531031614950323024741 < (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1503254182850590932265 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 ≤ (22797170975 : Int) * 9531031614950323024741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8027777432099732092475 rfl
  have hBridge5 : (rup q11EdgeS000G022082P02AtanRatio) = N3.frac (22797170975) 1099511627776 := root129_rup_cert (22797170975 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P02AtanUp = N3.frac (22797170975) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22797170975 : Int) * 1099511627776 = (22797170975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P02AtanRatio) = q11EdgeS000G022082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P02AtanH0 : Rat := ((8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G022082P02AtanH1 : Rat := ((9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G022082P02AtanH2 : Rat := ((19125768126747458126609706957775011554940731884675137268794252052789598437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G022082P02AtanH3 : Rat := ((9040018789001707139717416546147662986719920503935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G022082P02AtanH4 : Rat := ((3323376654180290207197463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G022082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P02AtanP1 : Rat := ((129927751104447027169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G022082P02AtanP2 : Rat := ((16881220507059135688317315322441824154561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G022082P02AtanP3 : Rat := ((2193339016380466420933591255730042190115808325204353222267809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G022082P02AtanP4 : Rat := ((284975605807953902237639144518413241128837948801420324977875011550837542417102721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G022082P02AtanP5 : Rat := ((37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G022082P02AtanP6 : Rat := ((4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G022082P02AtanH6_exact : hsum (-q11EdgeS000G022082P02AtanDown ^ 2) 6 0 = q11EdgeS000G022082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge8 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (-129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P02AtanH5_exact : hsum (-q11EdgeS000G022082P02AtanDown ^ 2) 5 1 = q11EdgeS000G022082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge8 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (-129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-129927751104447027169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH6)) = q11EdgeS000G022082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P02AtanDown ^ 2) 5 0 q11EdgeS000G022082P02AtanH6 q11EdgeS000G022082P02AtanH5 q11EdgeS000G022082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dde2dddd875ae90f : q11EdgeS000G022082P02AtanH4 = N3.frac (3323376654180290207197463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanH4_exact : hsum (-q11EdgeS000G022082P02AtanDown ^ 2) 4 2 = q11EdgeS000G022082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge8 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (-129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P02AtanH4 = N3.frac (3323376654180290207197463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dde2dddd875ae90f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-129927751104447027169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-129927751104447027169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH5) = N3.frac (-129927751104447027169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-129927751104447027169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323376654180290207197463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH5)) = N3.frac (3323376654180290207197463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323376654180290207197463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323376654180290207197463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH5)) = q11EdgeS000G022082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P02AtanDown ^ 2) 4 1 q11EdgeS000G022082P02AtanH5 q11EdgeS000G022082P02AtanH4 q11EdgeS000G022082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ebe37b7d915eaedb : q11EdgeS000G022082P02AtanH3 = N3.frac (9040018789001707139717416546147662986719920503935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanH3_exact : hsum (-q11EdgeS000G022082P02AtanDown ^ 2) 3 3 = q11EdgeS000G022082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge8 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (-129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P02AtanH3 = N3.frac (9040018789001707139717416546147662986719920503935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ebe37b7d915eaedb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P02AtanH4 = N3.frac (3323376654180290207197463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dde2dddd875ae90f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-129927751104447027169 : Int) * (3323376654180290207197463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-431798854750666666840479469191171057308872247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH4) = N3.frac (-431798854750666666840479469191171057308872247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-431798854750666666840479469191171057308872247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040018789001707139717416546147662986719920503935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH4)) = N3.frac (9040018789001707139717416546147662986719920503935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040018789001707139717416546147662986719920503935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040018789001707139717416546147662986719920503935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH4)) = q11EdgeS000G022082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P02AtanDown ^ 2) 3 2 q11EdgeS000G022082P02AtanH4 q11EdgeS000G022082P02AtanH3 q11EdgeS000G022082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8622c7553fccd86c : q11EdgeS000G022082P02AtanH2 = N3.frac (19125768126747458126609706957775011554940731884675137268794252052789598437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanH2_exact : hsum (-q11EdgeS000G022082P02AtanDown ^ 2) 2 4 = q11EdgeS000G022082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge8 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (-129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P02AtanH2 = N3.frac (19125768126747458126609706957775011554940731884675137268794252052789598437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8622c7553fccd86c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P02AtanH3 = N3.frac (9040018789001707139717416546147662986719920503935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ebe37b7d915eaedb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-129927751104447027169 : Int) * (9040018789001707139717416546147662986719920503935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1174549311196938431887258491380599850748437236234852423253019116410015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH3) = N3.frac (-1174549311196938431887258491380599850748437236234852423253019116410015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1174549311196938431887258491380599850748437236234852423253019116410015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19125768126747458126609706957775011554940731884675137268794252052789598437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH3)) = N3.frac (19125768126747458126609706957775011554940731884675137268794252052789598437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19125768126747458126609706957775011554940731884675137268794252052789598437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19125768126747458126609706957775011554940731884675137268794252052789598437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH3)) = q11EdgeS000G022082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P02AtanDown ^ 2) 2 3 q11EdgeS000G022082P02AtanH3 q11EdgeS000G022082P02AtanH2 q11EdgeS000G022082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb3c85465c2b3faa : q11EdgeS000G022082P02AtanH1 = N3.frac (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanH1_exact : hsum (-q11EdgeS000G022082P02AtanDown ^ 2) 1 5 = q11EdgeS000G022082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge8 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (-129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P02AtanH1 = N3.frac (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb3c85465c2b3faa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P02AtanH2 = N3.frac (19125768126747458126609706957775011554940731884675137268794252052789598437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8622c7553fccd86c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-129927751104447027169 : Int) * (19125768126747458126609706957775011554940731884675137268794252052789598437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2484968040853409802519458474344453119810317199738015510294128287998643501141274397189938934853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH2) = N3.frac (-2484968040853409802519458474344453119810317199738015510294128287998643501141274397189938934853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2484968040853409802519458474344453119810317199738015510294128287998643501141274397189938934853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH2)) = N3.frac (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH2)) = q11EdgeS000G022082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P02AtanDown ^ 2) 1 4 q11EdgeS000G022082P02AtanH2 q11EdgeS000G022082P02AtanH1 q11EdgeS000G022082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d95298130e8bc189 : q11EdgeS000G022082P02AtanH0 = N3.frac (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanH0_exact : hsum (-q11EdgeS000G022082P02AtanDown ^ 2) 0 6 = q11EdgeS000G022082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge8 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (-129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P02AtanH0 = N3.frac (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d95298130e8bc189
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P02AtanH1 = N3.frac (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb3c85465c2b3faa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-129927751104447027169 : Int) * (9634487791680440126003144879907814501435360477026566473899210000753656759923233082151721039236027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1251787331816289704398790975180115682147857402101180234447027144908766244159126305092573791493140162650471227072617563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH1) = N3.frac (-1251787331816289704398790975180115682147857402101180234447027144908766244159126305092573791493140162650471227072617563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1251787331816289704398790975180115682147857402101180234447027144908766244159126305092573791493140162650471227072617563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH1)) = N3.frac (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P02AtanDown ^ 2)) * q11EdgeS000G022082P02AtanH1)) = q11EdgeS000G022082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P02AtanDown ^ 2) 0 5 q11EdgeS000G022082P02AtanH1 q11EdgeS000G022082P02AtanH0 q11EdgeS000G022082P02AtanH1_exact hBridge33
theorem q11EdgeS000G022082P02AtanP0_exact : (q11EdgeS000G022082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d393e983a754209 : q11EdgeS000G022082P02AtanP1 = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanP1_exact : (q11EdgeS000G022082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P02AtanP1 = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d393e983a754209
  have hBridge2 : q11EdgeS000G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge10 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (129927751104447027169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02AtanP0 * (q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129927751104447027169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (129927751104447027169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P02AtanP0 * (q11EdgeS000G022082P02AtanDown ^ 2)) = q11EdgeS000G022082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02AtanDown ^ 2) 0 q11EdgeS000G022082P02AtanP0 q11EdgeS000G022082P02AtanP1 q11EdgeS000G022082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94f09b2544549976 : q11EdgeS000G022082P02AtanP2 = N3.frac (16881220507059135688317315322441824154561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanP2_exact : (q11EdgeS000G022082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P02AtanP2 = N3.frac (16881220507059135688317315322441824154561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94f09b2544549976
  have hBridge2 : q11EdgeS000G022082P02AtanP1 = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d393e983a754209
  have hBridge3 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge10 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129927751104447027169 : Int) * (129927751104447027169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16881220507059135688317315322441824154561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02AtanP1 * (q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (16881220507059135688317315322441824154561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16881220507059135688317315322441824154561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16881220507059135688317315322441824154561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P02AtanP1 * (q11EdgeS000G022082P02AtanDown ^ 2)) = q11EdgeS000G022082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02AtanDown ^ 2) 1 q11EdgeS000G022082P02AtanP1 q11EdgeS000G022082P02AtanP2 q11EdgeS000G022082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d8572d82489d1974 : q11EdgeS000G022082P02AtanP3 = N3.frac (2193339016380466420933591255730042190115808325204353222267809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanP3_exact : (q11EdgeS000G022082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P02AtanP3 = N3.frac (2193339016380466420933591255730042190115808325204353222267809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d8572d82489d1974
  have hBridge2 : q11EdgeS000G022082P02AtanP2 = N3.frac (16881220507059135688317315322441824154561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94f09b2544549976
  have hBridge3 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge10 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16881220507059135688317315322441824154561 : Int) * (129927751104447027169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2193339016380466420933591255730042190115808325204353222267809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02AtanP2 * (q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (2193339016380466420933591255730042190115808325204353222267809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2193339016380466420933591255730042190115808325204353222267809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2193339016380466420933591255730042190115808325204353222267809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P02AtanP2 * (q11EdgeS000G022082P02AtanDown ^ 2)) = q11EdgeS000G022082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02AtanDown ^ 2) 2 q11EdgeS000G022082P02AtanP2 q11EdgeS000G022082P02AtanP3 q11EdgeS000G022082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9f0464c63e53c28 : q11EdgeS000G022082P02AtanP4 = N3.frac (284975605807953902237639144518413241128837948801420324977875011550837542417102721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanP4_exact : (q11EdgeS000G022082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P02AtanP4 = N3.frac (284975605807953902237639144518413241128837948801420324977875011550837542417102721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9f0464c63e53c28
  have hBridge2 : q11EdgeS000G022082P02AtanP3 = N3.frac (2193339016380466420933591255730042190115808325204353222267809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d8572d82489d1974
  have hBridge3 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge10 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2193339016380466420933591255730042190115808325204353222267809 : Int) * (129927751104447027169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (284975605807953902237639144518413241128837948801420324977875011550837542417102721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02AtanP3 * (q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (284975605807953902237639144518413241128837948801420324977875011550837542417102721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284975605807953902237639144518413241128837948801420324977875011550837542417102721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (284975605807953902237639144518413241128837948801420324977875011550837542417102721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P02AtanP3 * (q11EdgeS000G022082P02AtanDown ^ 2)) = q11EdgeS000G022082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02AtanDown ^ 2) 3 q11EdgeS000G022082P02AtanP3 q11EdgeS000G022082P02AtanP4 q11EdgeS000G022082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f0e3c7a0ff2ba0f : q11EdgeS000G022082P02AtanP5 = N3.frac (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanP5_exact : (q11EdgeS000G022082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P02AtanP5 = N3.frac (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f0e3c7a0ff2ba0f
  have hBridge2 : q11EdgeS000G022082P02AtanP4 = N3.frac (284975605807953902237639144518413241128837948801420324977875011550837542417102721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9f0464c63e53c28
  have hBridge3 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge10 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284975605807953902237639144518413241128837948801420324977875011550837542417102721 : Int) * (129927751104447027169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02AtanP4 * (q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P02AtanP4 * (q11EdgeS000G022082P02AtanDown ^ 2)) = q11EdgeS000G022082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02AtanDown ^ 2) 4 q11EdgeS000G022082P02AtanP4 q11EdgeS000G022082P02AtanP5 q11EdgeS000G022082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_191d01b03993813a : q11EdgeS000G022082P02AtanP6 = N3.frac (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanP6_exact : (q11EdgeS000G022082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P02AtanP6 = N3.frac (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_191d01b03993813a
  have hBridge2 : q11EdgeS000G022082P02AtanP5 = N3.frac (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f0e3c7a0ff2ba0f
  have hBridge3 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11398585487 : Int) * (11398585487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (129927751104447027169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P02AtanDown ^ 2) = (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanDown) := pow_two q11EdgeS000G022082P02AtanDown
  have hBridge10 : (q11EdgeS000G022082P02AtanDown ^ 2) = N3.frac (129927751104447027169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37026239582254843271735917020155676130423241148174773897924604678652264707957778093054788830550826849 : Int) * (129927751104447027169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P02AtanP5 * (q11EdgeS000G022082P02AtanDown ^ 2)) = N3.frac (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P02AtanP5 * (q11EdgeS000G022082P02AtanDown ^ 2)) = q11EdgeS000G022082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P02AtanDown ^ 2) 5 q11EdgeS000G022082P02AtanP5 q11EdgeS000G022082P02AtanP6 q11EdgeS000G022082P02AtanP5_exact hBridge19
def q11EdgeS000G022082P02AtanSeries : QI := ⟨((391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Rat) / (45045 * 2 ^ 507)), ((391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082P02AtanShifted : QI := ⟨((391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Rat) / (45045 * 2 ^ 507)), ((391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082P02AtanPositive : QI := ⟨((558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221 : Rat) / (859165191650390625 * 2 ^ 507)), ((558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G022082P02AtanValue : QI := ⟨((1704314921157 : Rat) / 1099511627776), ((1704314921159 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aa8b39b7ab00e865 : q11EdgeS000G022082P02AtanSeries.lo = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd3088d196c0ab87 : q11EdgeS000G022082P02AtanSeries.hi = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanSeries_exact : atser q11EdgeS000G022082P02AtanRatio = q11EdgeS000G022082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P02AtanRatio q11EdgeS000G022082P02AtanDown q11EdgeS000G022082P02AtanUp q11EdgeS000G022082P02AtanH0 q11EdgeS000G022082P02AtanP6 q11EdgeS000G022082P02AtanSeries
    q11EdgeS000G022082P02AtanDown_exact q11EdgeS000G022082P02AtanUp_exact q11EdgeS000G022082P02AtanH0_exact q11EdgeS000G022082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P02AtanDown = N3.frac (11398585487) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082P02AtanUp = N3.frac (22797170975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P02AtanH0 = N3.frac (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d95298130e8bc189
  have hBridge7 : q11EdgeS000G022082P02AtanP6 = N3.frac (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_191d01b03993813a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11398585487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11398585487 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11398585487 : Int) * (8736537106780623420410601141632667681732335123216316272849766518180622493803062298882135110891785752342627351903366898597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (99584165071986583412704577753959757322088130154113859429307280765472165202489333356194761598584244704166048384854959756783964861739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanH0) = N3.frac (99584165071986583412704577753959757322088130154113859429307280765472165202489333356194761598584244704166048384854959756783964861739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11398585487 : Int) * (4810736040776831946767804389836286844307603825916887183163296817538329682146403516843123331523555562871086548132917660481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (54835586016186636834265451676842789529493681533841904714221465855465691781135318136333785662455490037580483179468802191724720039247 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanP6) = N3.frac (54835586016186636834265451676842789529493681533841904714221465855465691781135318136333785662455490037580483179468802191724720039247) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (54835586016186636834265451676842789529493681533841904714221465855465691781135318136333785662455490037580483179468802191724720039247 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (54835586016186636834265451676842789529493681533841904714221465855465691781135318136333785662455490037580483179468802191724720039247 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanP6) / (13 : Rat)) = N3.frac (54835586016186636834265451676842789529493681533841904714221465855465691781135318136333785662455490037580483179468802191724720039247) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((99584165071986583412704577753959757322088130154113859429307280765472165202489333356194761598584244704166048384854959756783964861739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (54835586016186636834265451676842789529493681533841904714221465855465691781135318136333785662455490037580483179468802191724720039247 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanH0) - ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanP6) / (13 : Rat))) = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((99584165071986583412704577753959757322088130154113859429307280765472165202489333356194761598584244704166048384854959756783964861739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (54835586016186636834265451676842789529493681533841904714221465855465691781135318136333785662455490037580483179468802191724720039247 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (391267072235942199379136832352575490157683976793778751067813575811985212014594525910760752686851467627132617063573399752540981415839039164150177722251541063 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanH0) + ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanP6) / (13 : Rat))) = N3.frac (391267072235942199379136832352575490157683976793778751067813575811985212014594525910760752686851467627132617063573399752540981415839039164150177722251541063) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22797170975 : Int) * 549755813888 - (11398585487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G022082P02AtanUp - q11EdgeS000G022082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((391267072235942199379136832352575490157683976793778751067813575811985212014594525910760752686851467627132617063573399752540981415839039164150177722251541063 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanH0) + ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P02AtanUp - q11EdgeS000G022082P02AtanDown)) = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P02AtanSeries.lo = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa8b39b7ab00e865
  have hBridge52 : q11EdgeS000G022082P02AtanSeries.hi = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd3088d196c0ab87
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanH0) - ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanP6) / (13 : Rat))) = q11EdgeS000G022082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanH0) + ((q11EdgeS000G022082P02AtanDown * q11EdgeS000G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P02AtanUp - q11EdgeS000G022082P02AtanDown)) = q11EdgeS000G022082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4949ab679567bb40 : q11EdgeS000G022082P02AtanShifted.lo = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4bfd38bf921ffff : q11EdgeS000G022082P02AtanShifted.hi = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanShifted_exact : atanS q11EdgeS000G022082P02AtanReduced = q11EdgeS000G022082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P02AtanReduced q11EdgeS000G022082P02AtanRatio q11EdgeS000G022082P02AtanIndex q11EdgeS000G022082P02AtanSeries q11EdgeS000G022082P02AtanShifted
    q11EdgeS000G022082P02AtanIndex_exact q11EdgeS000G022082P02AtanRatio_exact q11EdgeS000G022082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P02AtanSeries.lo = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa8b39b7ab00e865
  have hBridge5 : q11EdgeS000G022082P02AtanSeries.hi = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd3088d196c0ab87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P02AtanSeries.lo) = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P02AtanSeries.hi) = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P02AtanShifted.lo = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4949ab679567bb40
  have hBridge17 : q11EdgeS000G022082P02AtanShifted.hi = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4bfd38bf921ffff
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P02AtanSeries.lo) = q11EdgeS000G022082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P02AtanSeries.hi) = q11EdgeS000G022082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a0061bc4a27ca007 : q11EdgeS000G022082P02AtanPositive.lo = N3.frac (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5278fd85910aac86 : q11EdgeS000G022082P02AtanPositive.hi = N3.frac (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P02AtanPositive_exact : atanP q11EdgeS000G022082P02AtanMagnitude = q11EdgeS000G022082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P02AtanMagnitude q11EdgeS000G022082P02AtanReduced q11EdgeS000G022082P02AtanShifted q11EdgeS000G022082P02AtanPositive
    q11EdgeS000G022082P02AtanReduced_exact q11EdgeS000G022082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P02AtanMagnitude = N3.frac (9531031614950323024741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (1 : Int) * 197615515650000000000 < (9531031614950323024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9333416099300323024740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P02AtanShifted.lo = N3.frac (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4949ab679567bb40
  have hBridge24 : q11EdgeS000G022082P02AtanShifted.hi = N3.frac (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4bfd38bf921ffff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (391267072253107624604842871178574519358859901628061661631332084782987497811265042265147513228638477931392260110557579942038510874863142443504857997107722823 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P02AtanShifted.hi) = N3.frac (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (391267072235942199378756821741483316764422517213658230536374184598955687614924971152382375442808199872447823928932583206580548667405320364961525412379559353 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P02AtanShifted.lo) = N3.frac (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P02AtanPositive.lo = N3.frac (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0061bc4a27ca007
  have hBridge46 : q11EdgeS000G022082P02AtanPositive.hi = N3.frac (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5278fd85910aac86
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P02AtanShifted.hi) = q11EdgeS000G022082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P02AtanShifted.lo) = q11EdgeS000G022082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P02AtanValue_exact : atanI q11EdgeS000G022082P02AtanArgument = q11EdgeS000G022082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P02AtanArgument q11EdgeS000G022082P02AtanMagnitude q11EdgeS000G022082P02AtanPositive q11EdgeS000G022082P02AtanValue
    q11EdgeS000G022082P02AtanMagnitude_exact q11EdgeS000G022082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P02AtanArgument = N3.frac (9531031614950323024741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (0 : Int) * 197615515650000000000 ≤ (9531031614950323024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531031614950323024741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P02AtanPositive.lo = N3.frac (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0061bc4a27ca007
  have hBridge10 : q11EdgeS000G022082P02AtanPositive.hi = N3.frac (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5278fd85910aac86
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704314921157 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15979341293618257795711864843840363100095644509329194508258029852472570565121104647494536396753251900978972592291283155746945963266446764181487315283025742201263275114496 rfl
  have hInt13 : (558000380328680581011973514032156667814461023334594809197712503306540726843741475545384752270264002456122476142248046510754678438445929330398330118856800187695707268851221 : Int) * 1099511627776 < ((1704314921157 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 344005717135780449564503296029204568080565100031710486747295826778119096571227931789802585939233937451710701935359945844766216441785817713570425588192174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P02AtanPositive.lo) = N3.frac (1704314921157) 1099511627776 := root129_rdn_cert (1704314921157 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704314921159 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15979343280626445770176814516793145479361431064991979927844191254141713293230283843836274933788958506970960347526216766606882036633076130170260997621567210190240871350271 rfl
  have hInt17 : (558000380329007985517139643575346813256215815119764542655933577037028514403239232146820126716667913281217905620307243412097632010658805189728580954852248954199151891962347 : Int) * 1099511627776 ≤ (1704314921159 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 344005715148772261590038346356251785701299313476047701327709665376449953843118752593460847402198230845718714180125012233906280368419188347581651905853632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G022082P02AtanPositive.hi) = N3.frac (1704314921159) 1099511627776 := root129_rup_cert (1704314921159 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P02AtanValue.lo = N3.frac (1704314921157) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082P02AtanValue.hi = N3.frac (1704314921159) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704314921157 : Int) * 1099511627776 = (1704314921157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P02AtanPositive.lo) = q11EdgeS000G022082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704314921159 : Int) * 1099511627776 = (1704314921159 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P02AtanPositive.hi) = q11EdgeS000G022082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P02 : EV := ⟨⟨((-169103615843 : Rat) / 274877906944), ((-338207231685 : Rat) / 549755813888)⟩, ⟨((44326269847 : Rat) / 68719476736), ((709220317553 : Rat) / 1099511627776)⟩, ⟨((1704314921157 : Rat) / 1099511627776), ((1704314921159 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082P02AtU_exact : edge q11EdgeS000G022082P02U q11EdgeS000G022082Y = q11EdgeS000G022082P02 := by
  refine q11Edge082_exact q11EdgeS000G022082P02U q11EdgeS000G022082Y q11EdgeS000G022082P02LogArgument q11EdgeS000G022082P02AtanArgument q11EdgeS000G022082P02LogValue q11EdgeS000G022082P02AtanValue q11EdgeS000G022082P02
    q11EdgeS000G022082P02LogArgument_exact q11EdgeS000G022082P02AtanArgument_exact q11EdgeS000G022082P02LogValue_exact q11EdgeS000G022082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P02U = N3.frac (9531031614950323024741) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (9531031614950323024741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531031614950323024741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P02LogValue.lo = N3.frac (44326269847) (34359738368) := rfl
  have hBridge25 : q11EdgeS000G022082P02LogValue.hi = N3.frac (709220317553) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (44326269847 : Int) * (68719476736 : Int) = (44326269847 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.lo) = N3.frac (44326269847) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (709220317553 : Int) * (1099511627776 : Int) = (709220317553 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.hi) = N3.frac (709220317553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P02AtanValue.lo = N3.frac (1704314921157) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082P02AtanValue.hi = N3.frac (1704314921159) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((44326269847 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-24393206889 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.lo) - (1 : Rat)) = N3.frac (-24393206889) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343699732055719420340857733120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531031614950323024741 : Int) * (-24393206889 : Int) * (343699732055719420340857733120000 : Int) = (-232492426049083014999887478640749 : Int) * 5001489364887230045000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.lo) - (1 : Rat))) = N3.frac (-232492426049083014999887478640749) (343699732055719420340857733120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1704314921157 : Int) * (8592493301392985508521443328 : Int) = (526248549960046327511015625 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.lo) = N3.frac (526248549960046327511015625) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343699732055719420340857733120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343699732055719420340857733120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-232492426049083014999887478640749 : Int) * 8592493301392985508521443328 + (526248549960046327511015625 : Int) * 343699732055719420340857733120000) * (343699732055719420340857733120000 : Int) = (-211442484050681161899446853640749 : Int) * 343699732055719420340857733120000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.lo)) = N3.frac (-211442484050681161899446853640749) (343699732055719420340857733120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((709220317553 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390291310223 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390291310223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531031614950323024741 : Int) * (-390291310223 : Int) * (5499195712891510725453723729920000 : Int) = (-3719878816775797208383249335227243 : Int) * 5001489364887230045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3719878816775797208383249335227243) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1704314921159 : Int) * (8592493301392985508521443328 : Int) = (526248549960663875997421875 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.hi) = N3.frac (526248549960663875997421875) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3719878816775797208383249335227243 : Int) * 8592493301392985508521443328 + (526248549960663875997421875 : Int) * 5499195712891510725453723729920000) * (5499195712891510725453723729920000 : Int) = (-3383079744800972327744899335227243 : Int) * 5499195712891510725453723729920000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.hi)) = N3.frac (-3383079744800972327744899335227243) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343699732055719420340857733120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-676414463372 : Int) * 343699732055719420340857733120000 ≤ (-211442484050681161899446853640749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4275711620382794019626366795776 rfl
  have hInt80 : (-211442484050681161899446853640749 : Int) * 1099511627776 < ((-676414463372 : Int)+1) * 343699732055719420340857733120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339424020435336626321231366324223 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.lo))) = N3.frac (-676414463372) 1099511627776 := root129_rdn_cert (-676414463372 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499195712891510725453723729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-676414463370 : Int)-1) * 5499195712891510725453723729920000 < (-3383079744800972327744899335227243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5483256872945411910559086969618431 rfl
  have hInt84 : (-3383079744800972327744899335227243 : Int) * 1099511627776 ≤ (-676414463370 : Int) * 5499195712891510725453723729920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15938839946098814894636760301568 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.hi))) = N3.frac (-676414463370) 1099511627776 := root129_rup_cert (-676414463370 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P02.g.lo = N3.frac (-169103615843) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-676414463372 : Int) * 274877906944 = (-169103615843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.lo))) = q11EdgeS000G022082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P02.g.hi = N3.frac (-338207231685) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-676414463370 : Int) * 549755813888 = (-338207231685 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P02AtanValue.hi))) = q11EdgeS000G022082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P02.l.lo = N3.frac (44326269847) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (44326269847 : Int) * 68719476736 = (44326269847 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.lo) = q11EdgeS000G022082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P02.l.hi = N3.frac (709220317553) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (709220317553 : Int) * 1099511627776 = (709220317553 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P02LogValue.hi) = q11EdgeS000G022082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P02.a.lo = N3.frac (1704314921157) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704314921157 : Int) * 1099511627776 = (1704314921157 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082P02AtanValue.lo = q11EdgeS000G022082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P02.a.hi = N3.frac (1704314921159) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704314921159 : Int) * 1099511627776 = (1704314921159 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082P02AtanValue.hi = q11EdgeS000G022082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P02_exact : edge (q11EdgeS000G022082X - pinnedEdge 2) q11EdgeS000G022082Y = q11EdgeS000G022082P02 := by
  rw [q11EdgeS000G022082P02U_exact]
  exact q11EdgeS000G022082P02AtU_exact

end Li2Lean.P0.Q11Data
end
