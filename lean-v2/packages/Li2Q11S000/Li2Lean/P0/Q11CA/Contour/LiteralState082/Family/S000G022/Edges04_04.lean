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
def q11EdgeS000G022082P04U : Rat := ((8280659273728515513491 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082P04LogArgument : Rat := ((68608369899611681409080446357483055403007081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082P04AtanArgument : Rat := ((8280659273728515513491 : Rat) / 197615515650000000000)
theorem q11EdgeS000G022082P04U_exact : q11EdgeS000G022082X - pinnedEdge 4 = q11EdgeS000G022082P04U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (24 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (8280659273728515513491 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 4) = N3.frac (8280659273728515513491) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P04U = N3.frac (8280659273728515513491) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8280659273728515513491 : Int) * 5001489364887230045000 = (8280659273728515513491 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 4) = q11EdgeS000G022082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P04LogArgument_exact : q11EdgeS000G022082P04U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P04LogArgument := by
  have hBridge1 : q11EdgeS000G022082P04U = N3.frac (8280659273728515513491) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8280659273728515513491 : Int) * (8280659273728515513491 : Int) * (25014895867080067763764659912750702025000000 : Int) = (68569318007586066014157946357483055403007081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082P04U * q11EdgeS000G022082P04U) = N3.frac (68569318007586066014157946357483055403007081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04U ^ 2) = (q11EdgeS000G022082P04U * q11EdgeS000G022082P04U) := pow_two q11EdgeS000G022082P04U
  have hBridge8 : (q11EdgeS000G022082P04U ^ 2) = N3.frac (68569318007586066014157946357483055403007081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68569318007586066014157946357483055403007081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (68608369899611681409080446357483055403007081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P04U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (68608369899611681409080446357483055403007081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P04LogArgument = N3.frac (68608369899611681409080446357483055403007081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68608369899611681409080446357483055403007081 : Int) * 25014895867080067763764659912750702025000000 = (68608369899611681409080446357483055403007081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082P04U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P04AtanArgument_exact : q11EdgeS000G022082P04U / q11EdgeS000G022082Y = q11EdgeS000G022082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P04U = N3.frac (8280659273728515513491) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8280659273728515513491 : Int) * 1000297872977446009 * (197615515650000000000 : Int) = (8280659273728515513491 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P04U / q11EdgeS000G022082Y) = N3.frac (8280659273728515513491) (197615515650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P04AtanArgument = N3.frac (8280659273728515513491) (197615515650000000000) := rfl
  have hInt10 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8280659273728515513491 : Int) * 197615515650000000000 = (8280659273728515513491 : Int) * 197615515650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P04U / q11EdgeS000G022082Y) = q11EdgeS000G022082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P04LogK : Int := 2
def q11EdgeS000G022082P04LogDown : Rat := ((376953900129 : Rat) / 549755813888)
def q11EdgeS000G022082P04LogUp : Rat := ((753907800259 : Rat) / 1099511627776)
def q11EdgeS000G022082P04LogY : Rat := ((-172801913759 : Rat) / 926709714017)
theorem q11EdgeS000G022082P04LogK_exact : logRed q11EdgeS000G022082P04LogArgument = q11EdgeS000G022082P04LogK := by
  have hBridge1 : q11EdgeS000G022082P04LogArgument = N3.frac (68608369899611681409080446357483055403007081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1830016498056095365241974682299442406367321 : Int) * 68608369899611681409080446357483055403007081 + (-5019187346938185726468973039545420298168674 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P04LogArgument.num = (68608369899611681409080446357483055403007081 : Int) ∧ q11EdgeS000G022082P04LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (1830016498056095365241974682299442406367321) (-5019187346938185726468973039545420298168674) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68608369899611681409080446357483055403007081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68608369899611681409080446357483055403007081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68608369899611681409080446357483055403007081 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68608369899611681409080446357483055403007081 : Int) * 1 * (50029791734160135527529319825501404050000000 : Int) = (68608369899611681409080446357483055403007081 : Int) * 25014895867080067763764659912750702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P04LogArgument / pow2z (1 : Int)) = N3.frac (68608369899611681409080446357483055403007081) (50029791734160135527529319825501404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50029791734160135527529319825501404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50029791734160135527529319825501404049999999 rfl
  have hInt41 : (4 : Int) * 50029791734160135527529319825501404050000000 < (68608369899611681409080446357483055403007081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5705942762194502117124059770443550009021242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G022082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68608369899611681409080446357483055403007081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G022082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G022082P04LogDown_exact : rdn (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK) = q11EdgeS000G022082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogArgument = N3.frac (68608369899611681409080446357483055403007081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68608369899611681409080446357483055403007081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (68608369899611681409080446357483055403007081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK) = N3.frac (68608369899611681409080446357483055403007081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100059583468320271055058639651002808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753907800258 : Int) * 100059583468320271055058639651002808100000000 ≤ (68608369899611681409080446357483055403007081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46883755052791099363420366046402825764281856 rfl
  have hInt18 : (68608369899611681409080446357483055403007081 : Int) * 1099511627776 < ((753907800258 : Int)+1) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53175828415529171691638273604599982335718143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK)) = N3.frac (753907800258) 1099511627776 := root129_rdn_cert (753907800258 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P04LogDown = N3.frac (376953900129) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753907800258 : Int) * 549755813888 = (376953900129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK)) = q11EdgeS000G022082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P04LogUp_exact : rup (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK) = q11EdgeS000G022082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogArgument = N3.frac (68608369899611681409080446357483055403007081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68608369899611681409080446357483055403007081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (68608369899611681409080446357483055403007081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK) = N3.frac (68608369899611681409080446357483055403007081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100059583468320271055058639651002808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753907800259 : Int)-1) * 100059583468320271055058639651002808100000000 < (68608369899611681409080446357483055403007081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46883755052791099363420366046402825764281855 rfl
  have hInt18 : (68608369899611681409080446357483055403007081 : Int) * 1099511627776 ≤ (753907800259 : Int) * 100059583468320271055058639651002808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53175828415529171691638273604599982335718144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK)) = N3.frac (753907800259) 1099511627776 := root129_rup_cert (753907800259 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P04LogUp = N3.frac (753907800259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753907800259 : Int) * 1099511627776 = (753907800259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P04LogArgument / pow2z q11EdgeS000G022082P04LogK)) = q11EdgeS000G022082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P04LogY_exact : logCoordinate q11EdgeS000G022082P04LogDown = q11EdgeS000G022082P04LogY := by
  have hBridge1 : q11EdgeS000G022082P04LogDown = N3.frac (376953900129) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376953900129 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172801913759 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P04LogDown - (1 : Rat)) = N3.frac (-172801913759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376953900129 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926709714017 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P04LogDown + (1 : Rat)) = N3.frac (926709714017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172801913759 : Int) * 549755813888 * (926709714017 : Int) = (-172801913759 : Int) * 549755813888 * (926709714017 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P04LogDown - (1 : Rat)) / (q11EdgeS000G022082P04LogDown + (1 : Rat))) = N3.frac (-172801913759) (926709714017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P04LogDown = ((q11EdgeS000G022082P04LogDown - (1 : Rat)) / (q11EdgeS000G022082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P04LogDown = N3.frac (-172801913759) (926709714017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt23 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172801913759 : Int) * 926709714017 = (-172801913759 : Int) * 926709714017 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P04LogDown = q11EdgeS000G022082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P04LogH0 : Rat := ((1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452 : Rat) / 1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785)
def q11EdgeS000G022082P04LogH1 : Rat := ((641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107 : Rat) / 1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065)
def q11EdgeS000G022082P04LogH2 : Rat := ((450134733504469037247868675844368709333582843955800601746698687463359127392 : Rat) / 2194651324945067211299832745529191517633134889424235616270389278409506096585)
def q11EdgeS000G022082P04LogH3 : Rat := ((75045414447836740397008733968285908274563064258415 : Rat) / 511102607198446637853435963219021580125975582784053)
def q11EdgeS000G022082P04LogH4 : Rat := ((9715444347177125050629908 : Rat) / 85020298511293522701352611)
def q11EdgeS000G022082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P04LogP1 : Rat := ((29860501398772873510081 : Rat) / 858790894053469926276289)
def q11EdgeS000G022082P04LogP2 : Rat := ((891649543786116735461099068649060925608626561 : Rat) / 737521799709158207580715675640723780845563611521)
def q11EdgeS000G022082P04LogP3 : Rat := ((26625102449440533304895443257664018301740447125939994309453597861441 : Rat) / 633377005756152153333285063644788316777239506327340726196360542109525569)
def q11EdgeS000G022082P04LogP4 : Rat := ((795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721 : Rat) / 543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441)
def q11EdgeS000G022082P04LogP5 : Rat := ((23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401 : Rat) / 467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449)
def q11EdgeS000G022082P04LogP6 : Rat := ((708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481 : Rat) / 401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761)
theorem q11EdgeS000G022082P04LogH6_exact : hsum (q11EdgeS000G022082P04LogY ^ 2) 6 0 = q11EdgeS000G022082P04LogH6 := by
  have hBridge1 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt2 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge6 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge8 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P04LogH5_exact : hsum (q11EdgeS000G022082P04LogY ^ 2) 5 1 = q11EdgeS000G022082P04LogH5 := by
  have hBridge1 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt2 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge6 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge8 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29860501398772873510081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858790894053469926276289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH6)) = q11EdgeS000G022082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 5 0 q11EdgeS000G022082P04LogH6 q11EdgeS000G022082P04LogH5 q11EdgeS000G022082P04LogH6_exact hBridge32
theorem q11EdgeS000G022082P04LogH4_exact : hsum (q11EdgeS000G022082P04LogY ^ 2) 4 2 = q11EdgeS000G022082P04LogH4 := by
  have hBridge1 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt2 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge6 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge8 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogH4 = N3.frac (9715444347177125050629908) (85020298511293522701352611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9446699834588169189039179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29860501398772873510081 : Int) * (1 : Int) * (9446699834588169189039179 : Int) = (29860501398772873510081 : Int) * 858790894053469926276289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH5) = N3.frac (29860501398772873510081) (9446699834588169189039179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9446699834588169189039179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85020298511293522701352611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9446699834588169189039179 + (29860501398772873510081 : Int) * 9) * (85020298511293522701352611 : Int) = (9715444347177125050629908 : Int) * 9 * 9446699834588169189039179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH5)) = N3.frac (9715444347177125050629908) (85020298511293522701352611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85020298511293522701352611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85020298511293522701352611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9715444347177125050629908 : Int) * 85020298511293522701352611 = (9715444347177125050629908 : Int) * 85020298511293522701352611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH5)) = q11EdgeS000G022082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 4 1 q11EdgeS000G022082P04LogH5 q11EdgeS000G022082P04LogH4 q11EdgeS000G022082P04LogH5_exact hBridge32
theorem q11EdgeS000G022082P04LogH3_exact : hsum (q11EdgeS000G022082P04LogY ^ 2) 3 3 = q11EdgeS000G022082P04LogH3 := by
  have hBridge1 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt2 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge6 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge8 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogH3 = N3.frac (75045414447836740397008733968285908274563064258415) (511102607198446637853435963219021580125975582784053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P04LogH4 = N3.frac (9715444347177125050629908) (85020298511293522701352611) := rfl
  have hInt19 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85020298511293522701352611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73014658171206662550490851888431654303710797540579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29860501398772873510081 : Int) * (9715444347177125050629908 : Int) * (73014658171206662550490851888431654303710797540579 : Int) = (290108039518582549502554582836321995836038102548 : Int) * 858790894053469926276289 * 85020298511293522701352611 := rfl
  have hBridge23 : ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH4) = N3.frac (290108039518582549502554582836321995836038102548) (73014658171206662550490851888431654303710797540579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73014658171206662550490851888431654303710797540579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (511102607198446637853435963219021580125975582784053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73014658171206662550490851888431654303710797540579 + (290108039518582549502554582836321995836038102548 : Int) * 7) * (511102607198446637853435963219021580125975582784053 : Int) = (75045414447836740397008733968285908274563064258415 : Int) * 7 * 73014658171206662550490851888431654303710797540579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH4)) = N3.frac (75045414447836740397008733968285908274563064258415) (511102607198446637853435963219021580125975582784053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (511102607198446637853435963219021580125975582784053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (511102607198446637853435963219021580125975582784053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75045414447836740397008733968285908274563064258415 : Int) * 511102607198446637853435963219021580125975582784053 = (75045414447836740397008733968285908274563064258415 : Int) * 511102607198446637853435963219021580125975582784053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH4)) = q11EdgeS000G022082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 3 2 q11EdgeS000G022082P04LogH4 q11EdgeS000G022082P04LogH3 q11EdgeS000G022082P04LogH4_exact hBridge32
theorem q11EdgeS000G022082P04LogH2_exact : hsum (q11EdgeS000G022082P04LogY ^ 2) 2 4 = q11EdgeS000G022082P04LogH2 := by
  have hBridge1 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt2 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge6 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge8 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogH2 = N3.frac (450134733504469037247868675844368709333582843955800601746698687463359127392) (2194651324945067211299832745529191517633134889424235616270389278409506096585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P04LogH3 = N3.frac (75045414447836740397008733968285908274563064258415) (511102607198446637853435963219021580125975582784053) := rfl
  have hInt19 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (511102607198446637853435963219021580125975582784053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438930264989013442259966549105838303526626977884847123254077855681901219317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29860501398772873510081 : Int) * (75045414447836740397008733968285908274563064258415 : Int) * (438930264989013442259966549105838303526626977884847123254077855681901219317 : Int) = (2240893703091118997580425347706081161391173214190695698524166356291581615 : Int) * 858790894053469926276289 * 511102607198446637853435963219021580125975582784053 := rfl
  have hBridge23 : ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH3) = N3.frac (2240893703091118997580425347706081161391173214190695698524166356291581615) (438930264989013442259966549105838303526626977884847123254077855681901219317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438930264989013442259966549105838303526626977884847123254077855681901219317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2194651324945067211299832745529191517633134889424235616270389278409506096585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438930264989013442259966549105838303526626977884847123254077855681901219317 + (2240893703091118997580425347706081161391173214190695698524166356291581615 : Int) * 5) * (2194651324945067211299832745529191517633134889424235616270389278409506096585 : Int) = (450134733504469037247868675844368709333582843955800601746698687463359127392 : Int) * 5 * 438930264989013442259966549105838303526626977884847123254077855681901219317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH3)) = N3.frac (450134733504469037247868675844368709333582843955800601746698687463359127392) (2194651324945067211299832745529191517633134889424235616270389278409506096585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2194651324945067211299832745529191517633134889424235616270389278409506096585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2194651324945067211299832745529191517633134889424235616270389278409506096585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (450134733504469037247868675844368709333582843955800601746698687463359127392 : Int) * 2194651324945067211299832745529191517633134889424235616270389278409506096585 = (450134733504469037247868675844368709333582843955800601746698687463359127392 : Int) * 2194651324945067211299832745529191517633134889424235616270389278409506096585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH3)) = q11EdgeS000G022082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 2 3 q11EdgeS000G022082P04LogH3 q11EdgeS000G022082P04LogH2 q11EdgeS000G022082P04LogH3_exact hBridge32
theorem q11EdgeS000G022082P04LogH1_exact : hsum (q11EdgeS000G022082P04LogY ^ 2) 1 5 = q11EdgeS000G022082P04LogH1 := by
  have hBridge1 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt2 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge6 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge8 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogH1 = N3.frac (641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107) (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P04LogH2 = N3.frac (450134733504469037247868675844368709333582843955800601746698687463359127392) (2194651324945067211299832745529191517633134889424235616270389278409506096585) := rfl
  have hInt19 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2194651324945067211299832745529191517633134889424235616270389278409506096585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29860501398772873510081 : Int) * (450134733504469037247868675844368709333582843955800601746698687463359127392 : Int) * (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) = (13441248839446452337480671166489123671018872981151209517606459505176903291498558052878524275238752 : Int) * 858790894053469926276289 * 2194651324945067211299832745529191517633134889424235616270389278409506096585 := rfl
  have hBridge23 : ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH2) = N3.frac (13441248839446452337480671166489123671018872981151209517606459505176903291498558052878524275238752) (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 + (13441248839446452337480671166489123671018872981151209517606459505176903291498558052878524275238752 : Int) * 3) * (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) = (641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107 : Int) * 3 * 1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH2)) = N3.frac (641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107) (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107 : Int) * 1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 = (641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107 : Int) * 1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH2)) = q11EdgeS000G022082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 1 4 q11EdgeS000G022082P04LogH2 q11EdgeS000G022082P04LogH1 q11EdgeS000G022082P04LogH2_exact hBridge32
theorem q11EdgeS000G022082P04LogH0_exact : hsum (q11EdgeS000G022082P04LogY ^ 2) 0 6 = q11EdgeS000G022082P04LogH0 := by
  have hBridge1 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt2 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge6 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge8 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P04LogH0 = N3.frac (1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452) (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P04LogH1 = N3.frac (641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107) (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065) := rfl
  have hInt19 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29860501398772873510081 : Int) * (641690106667848657613894998951310784332358495123956763872393733040506697850219147724022801818363107 : Int) * (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) = (19161188327734009247456766455209759203366538720188946221138860346349827676215515731341840761377650263772162109908882981667 : Int) * 858790894053469926276289 * 1884746573485206615829242983354464981984018866428416663064361820605989383676161769013432832629373065 := rfl
  have hBridge23 : ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH1) = N3.frac (19161188327734009247456766455209759203366538720188946221138860346349827676215515731341840761377650263772162109908882981667) (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 + (19161188327734009247456766455209759203366538720188946221138860346349827676215515731341840761377650263772162109908882981667 : Int) * 1) * (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) = (1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452 : Int) * 1 * 1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH1)) = N3.frac (1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452) (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452 : Int) * 1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 = (1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452 : Int) * 1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P04LogY ^ 2) * q11EdgeS000G022082P04LogH1)) = q11EdgeS000G022082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 0 5 q11EdgeS000G022082P04LogH1 q11EdgeS000G022082P04LogH0 q11EdgeS000G022082P04LogH1_exact hBridge32
theorem q11EdgeS000G022082P04LogP0_exact : (q11EdgeS000G022082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P04LogP0 := by
  have hBridge1 : q11EdgeS000G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P04LogP1_exact : (q11EdgeS000G022082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P04LogP1 := by
  have hBridge1 : q11EdgeS000G022082P04LogP1 = N3.frac (29860501398772873510081) (858790894053469926276289) := rfl
  have hBridge2 : q11EdgeS000G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt4 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge8 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge10 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29860501398772873510081 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 1 * 858790894053469926276289 := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogP0 * (q11EdgeS000G022082P04LogY ^ 2)) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29860501398772873510081 : Int) * 858790894053469926276289 = (29860501398772873510081 : Int) * 858790894053469926276289 := rfl
  have hBridge19 : (q11EdgeS000G022082P04LogP0 * (q11EdgeS000G022082P04LogY ^ 2)) = q11EdgeS000G022082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 0 q11EdgeS000G022082P04LogP0 q11EdgeS000G022082P04LogP1 q11EdgeS000G022082P04LogP0_exact hBridge19
theorem q11EdgeS000G022082P04LogP2_exact : (q11EdgeS000G022082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P04LogP2 := by
  have hBridge1 : q11EdgeS000G022082P04LogP2 = N3.frac (891649543786116735461099068649060925608626561) (737521799709158207580715675640723780845563611521) := rfl
  have hBridge2 : q11EdgeS000G022082P04LogP1 = N3.frac (29860501398772873510081) (858790894053469926276289) := rfl
  have hBridge3 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt4 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge8 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge10 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge9.trans hBridge8
  have hInt11 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737521799709158207580715675640723780845563611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29860501398772873510081 : Int) * (29860501398772873510081 : Int) * (737521799709158207580715675640723780845563611521 : Int) = (891649543786116735461099068649060925608626561 : Int) * 858790894053469926276289 * 858790894053469926276289 := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogP1 * (q11EdgeS000G022082P04LogY ^ 2)) = N3.frac (891649543786116735461099068649060925608626561) (737521799709158207580715675640723780845563611521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737521799709158207580715675640723780845563611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737521799709158207580715675640723780845563611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (891649543786116735461099068649060925608626561 : Int) * 737521799709158207580715675640723780845563611521 = (891649543786116735461099068649060925608626561 : Int) * 737521799709158207580715675640723780845563611521 := rfl
  have hBridge19 : (q11EdgeS000G022082P04LogP1 * (q11EdgeS000G022082P04LogY ^ 2)) = q11EdgeS000G022082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 1 q11EdgeS000G022082P04LogP1 q11EdgeS000G022082P04LogP2 q11EdgeS000G022082P04LogP1_exact hBridge19
theorem q11EdgeS000G022082P04LogP3_exact : (q11EdgeS000G022082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P04LogP3 := by
  have hBridge1 : q11EdgeS000G022082P04LogP3 = N3.frac (26625102449440533304895443257664018301740447125939994309453597861441) (633377005756152153333285063644788316777239506327340726196360542109525569) := rfl
  have hBridge2 : q11EdgeS000G022082P04LogP2 = N3.frac (891649543786116735461099068649060925608626561) (737521799709158207580715675640723780845563611521) := rfl
  have hBridge3 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt4 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge8 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge10 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge9.trans hBridge8
  have hInt11 : (737521799709158207580715675640723780845563611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633377005756152153333285063644788316777239506327340726196360542109525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (891649543786116735461099068649060925608626561 : Int) * (29860501398772873510081 : Int) * (633377005756152153333285063644788316777239506327340726196360542109525569 : Int) = (26625102449440533304895443257664018301740447125939994309453597861441 : Int) * 737521799709158207580715675640723780845563611521 * 858790894053469926276289 := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogP2 * (q11EdgeS000G022082P04LogY ^ 2)) = N3.frac (26625102449440533304895443257664018301740447125939994309453597861441) (633377005756152153333285063644788316777239506327340726196360542109525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633377005756152153333285063644788316777239506327340726196360542109525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633377005756152153333285063644788316777239506327340726196360542109525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26625102449440533304895443257664018301740447125939994309453597861441 : Int) * 633377005756152153333285063644788316777239506327340726196360542109525569 = (26625102449440533304895443257664018301740447125939994309453597861441 : Int) * 633377005756152153333285063644788316777239506327340726196360542109525569 := rfl
  have hBridge19 : (q11EdgeS000G022082P04LogP2 * (q11EdgeS000G022082P04LogY ^ 2)) = q11EdgeS000G022082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 2 q11EdgeS000G022082P04LogP2 q11EdgeS000G022082P04LogP3 q11EdgeS000G022082P04LogP2_exact hBridge19
theorem q11EdgeS000G022082P04LogP4_exact : (q11EdgeS000G022082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P04LogP4 := by
  have hBridge1 : q11EdgeS000G022082P04LogP4 = N3.frac (795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721) (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441) := rfl
  have hBridge2 : q11EdgeS000G022082P04LogP3 = N3.frac (26625102449440533304895443257664018301740447125939994309453597861441) (633377005756152153333285063644788316777239506327340726196360542109525569) := rfl
  have hBridge3 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt4 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge8 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge10 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge9.trans hBridge8
  have hInt11 : (633377005756152153333285063644788316777239506327340726196360542109525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26625102449440533304895443257664018301740447125939994309453597861441 : Int) * (29860501398772873510081 : Int) * (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 : Int) = (795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721 : Int) * 633377005756152153333285063644788316777239506327340726196360542109525569 * 858790894053469926276289 := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogP3 * (q11EdgeS000G022082P04LogY ^ 2)) = N3.frac (795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721) (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721 : Int) * 543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 = (795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721 : Int) * 543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 := rfl
  have hBridge19 : (q11EdgeS000G022082P04LogP3 * (q11EdgeS000G022082P04LogY ^ 2)) = q11EdgeS000G022082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 3 q11EdgeS000G022082P04LogP3 q11EdgeS000G022082P04LogP4 q11EdgeS000G022082P04LogP3_exact hBridge19
theorem q11EdgeS000G022082P04LogP5_exact : (q11EdgeS000G022082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P04LogP5 := by
  have hBridge1 : q11EdgeS000G022082P04LogP5 = N3.frac (23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401) (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449) := rfl
  have hBridge2 : q11EdgeS000G022082P04LogP4 = N3.frac (795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721) (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441) := rfl
  have hBridge3 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt4 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge8 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge10 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge9.trans hBridge8
  have hInt11 : (543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (795038908933990105455061279449337217324671362366717446103186835226217358694884140754686721 : Int) * (29860501398772873510081 : Int) * (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 : Int) = (23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401 : Int) * 543938405046235675563995088991187584988172833024074073034447855874744410873351159888436603933441 * 858790894053469926276289 := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogP4 * (q11EdgeS000G022082P04LogY ^ 2)) = N3.frac (23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401) (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401 : Int) * 467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 = (23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401 : Int) * 467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 := rfl
  have hBridge19 : (q11EdgeS000G022082P04LogP4 * (q11EdgeS000G022082P04LogY ^ 2)) = q11EdgeS000G022082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 4 q11EdgeS000G022082P04LogP4 q11EdgeS000G022082P04LogP5 q11EdgeS000G022082P04LogP4_exact hBridge19
theorem q11EdgeS000G022082P04LogP6_exact : (q11EdgeS000G022082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P04LogP6 := by
  have hBridge1 : q11EdgeS000G022082P04LogP6 = N3.frac (708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481) (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761) := rfl
  have hBridge2 : q11EdgeS000G022082P04LogP5 = N3.frac (23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401) (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449) := rfl
  have hBridge3 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hInt4 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge8 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge10 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge9.trans hBridge8
  have hInt11 : (467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23740260452302270745857806203904579204951739121804678768067345345627369030221891728144119338435230348410790334401 : Int) * (29860501398772873510081 : Int) * (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 : Int) = (708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481 : Int) * 467129349179675193568961742829137778472316780662979835629279647710113828504524375946616351781359904968682660059532480449 * 858790894053469926276289 := rfl
  have hBridge15 : (q11EdgeS000G022082P04LogP5 * (q11EdgeS000G022082P04LogY ^ 2)) = N3.frac (708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481) (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481 : Int) * 401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 = (708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481 : Int) * 401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 := rfl
  have hBridge19 : (q11EdgeS000G022082P04LogP5 * (q11EdgeS000G022082P04LogY ^ 2)) = q11EdgeS000G022082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04LogY ^ 2) 5 q11EdgeS000G022082P04LogP5 q11EdgeS000G022082P04LogP6 q11EdgeS000G022082P04LogP5_exact hBridge19
def q11EdgeS000G022082P04LogPositive : QI := ⟨((554672310227 : Rat) / 549755813888), ((554672310979 : Rat) / 549755813888)⟩
theorem q11EdgeS000G022082P04LogPositive_exact : logPos q11EdgeS000G022082P04LogArgument q11EdgeS000G022082P04LogK = q11EdgeS000G022082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P04LogArgument q11EdgeS000G022082P04LogK q11EdgeS000G022082P04LogDown q11EdgeS000G022082P04LogUp q11EdgeS000G022082P04LogY q11EdgeS000G022082P04LogH0 q11EdgeS000G022082P04LogP6 q11EdgeS000G022082P04LogPositive
    q11EdgeS000G022082P04LogDown_exact q11EdgeS000G022082P04LogUp_exact q11EdgeS000G022082P04LogY_exact q11EdgeS000G022082P04LogH0_exact q11EdgeS000G022082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P04LogDown = N3.frac (376953900129) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082P04LogUp = N3.frac (753907800259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P04LogY = N3.frac (-172801913759) (926709714017) := rfl
  have hBridge7 : q11EdgeS000G022082P04LogH0 = N3.frac (1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452) (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785) := rfl
  have hBridge8 : q11EdgeS000G022082P04LogP6 = N3.frac (708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481) (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376953900129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376953900128 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926709714017 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926709714016 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172801913759 : Int) * 1 < (0 : Int) * 926709714017 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172801913758 rfl
  have hBridge16 : q11EdgeS000G022082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082P04LogY) = N3.frac (172801913759) (926709714017) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172801913759) (926709714017))
  have hInt18 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172801913759 : Int) * (1637764383235308554963909205358172161609944183717414076676592839661894243444392478386367499683789720980257579216188927737452 : Int) * (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 : Int) = (-283008819709389614318628349861809086576396185431540239304361209213211563774256460162269348161638691135121143145321989907537863498402068 : Int) * 926709714017 * 1618603194907574545716452438902962402406577644997225130455453979315544415768176962655025658922412070716485417106280044755785 := rfl
  have hBridge22 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0) = N3.frac (-283008819709389614318628349861809086576396185431540239304361209213211563774256460162269348161638691135121143145321989907537863498402068) (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-283008819709389614318628349861809086576396185431540239304361209213211563774256460162269348161638691135121143145321989907537863498402068 : Int) * (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 : Int) = (-566017639418779228637256699723618173152792370863080478608722418426423127548512920324538696323277382270242286290643979815075726996804136 : Int) * 1 * 1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) = N3.frac (-566017639418779228637256699723618173152792370863080478608722418426423127548512920324538696323277382270242286290643979815075726996804136) (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371764828935031356407431679095169390782861012222311160337694905113000811164931645353556655344087144159560357585155673602150727595115071525053335317515507937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172801913759 : Int) * (708896080443204286351269529529863684980189124706900233548090473934019710207873345025900817881042715480107419912113972098441848634596481 : Int) * (371764828935031356407431679095169390782861012222311160337694905113000811164931645353556655344087144159560357585155673602150727595115071525053335317515507937 : Int) = (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079 : Int) * 926709714017 * 401166431420628797976839799835704661865294780940001184730987814996157489625707072311880001632080856909863991150186633041592952195392646264773761 := rfl
  have hBridge32 : ((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) = N3.frac (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079) (371764828935031356407431679095169390782861012222311160337694905113000811164931645353556655344087144159560357585155673602150727595115071525053335317515507937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926709714017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172801913759 : Int) * (-172801913759 : Int) * (858790894053469926276289 : Int) = (29860501398772873510081 : Int) * 926709714017 * 926709714017 := rfl
  have hBridge37 : (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) = N3.frac (29860501398772873510081) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082P04LogY ^ 2) = (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogY) := pow_two q11EdgeS000G022082P04LogY
  have hBridge39 : (q11EdgeS000G022082P04LogY ^ 2) = N3.frac (29860501398772873510081) (858790894053469926276289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858790894053469926276289 - (29860501398772873510081 : Int) * 1) * (858790894053469926276289 : Int) = (828930392654697052766208 : Int) * 1 * 858790894053469926276289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2)) = N3.frac (828930392654697052766208) (858790894053469926276289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (371764828935031356407431679095169390782861012222311160337694905113000811164931645353556655344087144159560357585155673602150727595115071525053335317515507937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858790894053469926276289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (358838417778024040018886635547200986198865109784690910690152479166326379416383413260333385750705730753187019428437491492852429132651235468493777655419633664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828930392654697052766208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079 : Int) * 858790894053469926276289 * (358838417778024040018886635547200986198865109784690910690152479166326379416383413260333385750705730753187019428437491492852429132651235468493777655419633664 : Int) = (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079 : Int) * 371764828935031356407431679095169390782861012222311160337694905113000811164931645353556655344087144159560357585155673602150727595115071525053335317515507937 * (828930392654697052766208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))) = N3.frac (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079) (358838417778024040018886635547200986198865109784690910690152479166326379416383413260333385750705730753187019428437491492852429132651235468493777655419633664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (358838417778024040018886635547200986198865109784690910690152479166326379416383413260333385750705730753187019428437491492852429132651235468493777655419633664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079 : Int) * (179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 : Int) = (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079 : Int) * 1 * 358838417778024040018886635547200986198865109784690910690152479166326379416383413260333385750705730753187019428437491492852429132651235468493777655419633664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2)))) = N3.frac (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079) (179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G022082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G022082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G022082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753907800259 : Int) * 549755813888 - (376953900129 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G022082P04LogUp - q11EdgeS000G022082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753907800258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376953900129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753907800258 : Int) = (1 : Int) * 1099511627776 * (376953900129 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082P04LogUp - q11EdgeS000G022082P04LogDown) / q11EdgeS000G022082P04LogDown) = N3.frac (1) (753907800258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7675155046918847522626186371426243315920170403728111145317150248835314226405978561401575195223428129998722359997135234708232512003929203076116910963142164480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-566017639418779228637256699723618173152792370863080478608722418426423127548512920324538696323277382270242286290643979815075726996804136 : Int) * 179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 - (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079 : Int) * 1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345) * (7675155046918847522626186371426243315920170403728111145317150248835314226405978561401575195223428129998722359997135234708232512003929203076116910963142164480 : Int) = (-2896229783591411679258018734325031967371694120741082936870880247224782573122201033873149699902020668799269804887492695181218690455104652905046925155034989159 : Int) * 1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 * 179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) = N3.frac (-2896229783591411679258018734325031967371694120741082936870880247224782573122201033873149699902020668799269804887492695181218690455104652905046925155034989159) (7675155046918847522626186371426243315920170403728111145317150248835314226405978561401575195223428129998722359997135234708232512003929203076116910963142164480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7675155046918847522626186371426243315920170403728111145317150248835314226405978561401575195223428129998722359997135234708232512003929203076116910963142164480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (731959824268231155645960461752533275215165176747141947299685501941234038010213714733274001619665921211120830535615466566870928955452843005763712974848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2896229783591411679258018734325031967371694120741082936870880247224782573122201033873149699902020668799269804887492695181218690455104652905046925155034989159 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7675155046918847522626186371426243315920170403728111145317150248835314226405978561401575195223428129998722359997135234708232512003929203076116910963142164480) * (731959824268231155645960461752533275215165176747141947299685501941234038010213714733274001619665921211120830535615466566870928955452843005763712974848000000000000000000000 : Int) = (738505781047158828182171085146328160269364254230481750002787739297806358445521092685833263702150707191892156541978652974951266381183914419279785908339327350813111338102857 : Int) * 7675155046918847522626186371426243315920170403728111145317150248835314226405978561401575195223428129998722359997135234708232512003929203076116910963142164480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) + ((q11EdgeS000G022082P04LogK : Rat) * L2.lo)) = N3.frac (738505781047158828182171085146328160269364254230481750002787739297806358445521092685833263702150707191892156541978652974951266381183914419279785908339327350813111338102857) (731959824268231155645960461752533275215165176747141947299685501941234038010213714733274001619665921211120830535615466566870928955452843005763712974848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-566017639418779228637256699723618173152792370863080478608722418426423127548512920324538696323277382270242286290643979815075726996804136 : Int) * 179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 + (122498599356839713587691218021984008306972584751111470309794088655875911419547101729960564752767508441388696655709117965933880586032073013526882079 : Int) * 1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345) * (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 : Int) = (-26066067957998783608555589146403049829417560690300856173482090086481594893075357511807078967048551159562446744118137831734947380326853824900726105979615701601 : Int) * 1499975303859800918008002332027546453148302841955083851402939274129412798939188618431486517407785474445502981173911739970347477956338345 * 179419208889012020009443317773600493099432554892345455345076239583163189708191706630166692875352865376593509714218745746426214566325617734246888827709816832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) = N3.frac (-26066067957998783608555589146403049829417560690300856173482090086481594893075357511807078967048551159562446744118137831734947380326853824900726105979615701601) (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753907800258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26066067957998783608555589146403049829417560690300856173482090086481594893075357511807078967048551159562446744118137831734947380326853824900726105979615701601 : Int) * 753907800258 + (1 : Int) * 69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320) * (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 : Int) = (-26066067957907159148112773039566923287446360044791270296943765580274116167377084703371485884610312476413200545952416529855303581406845313930720003114751486561 : Int) * 69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 * 753907800258 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) + ((q11EdgeS000G022082P04LogUp - q11EdgeS000G022082P04LogDown) / q11EdgeS000G022082P04LogDown)) = N3.frac (-26066067957907159148112773039566923287446360044791270296943765580274116167377084703371485884610312476413200545952416529855303581406845313930720003114751486561) (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6587638418414080400813644155772799476936486590724277525697169517471106342091923432599466014576993290900087474820539199101838360599075587051873416773632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26066067957907159148112773039566923287446360044791270296943765580274116167377084703371485884610312476413200545952416529855303581406845313930720003114751486561 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320) * (6587638418414080400813644155772799476936486590724277525697169517471106342091923432599466014576993290900087474820539199101838360599075587051873416773632000000000000000000000 : Int) = (6646552038428597579302109609628540172838302488186120543362026576899559688715152605203487787185702834309153742407188621052099852933074224337522066066044598387139217138191727 : Int) * 69076395422269627703635677342836189843281533633553000307854352239517828037653807052614176757010853169988501239974217112374092608035362827685052198668279480320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) + ((q11EdgeS000G022082P04LogUp - q11EdgeS000G022082P04LogDown) / q11EdgeS000G022082P04LogDown)) + ((q11EdgeS000G022082P04LogK : Rat) * L2.hi)) = N3.frac (6646552038428597579302109609628540172838302488186120543362026576899559688715152605203487787185702834309153742407188621052099852933074224337522066066044598387139217138191727) (6587638418414080400813644155772799476936486590724277525697169517471106342091923432599466014576993290900087474820539199101838360599075587051873416773632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (731959824268231155645960461752533275215165176747141947299685501941234038010213714733274001619665921211120830535615466566870928955452843005763712974848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109344620454 : Int) * 731959824268231155645960461752533275215165176747141947299685501941234038010213714733274001619665921211120830535615466566870928955452843005763712974848000000000000000000000 ≤ (738505781047158828182171085146328160269364254230481750002787739297806358445521092685833263702150707191892156541978652974951266381183914419279785908339327350813111338102857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730423344581825249804960780663163610149273365794156428581438291651478889333424376524307468397789274452362720414934760554877843245600457162410740108449844520593791786156032 rfl
  have hInt115 : (738505781047158828182171085146328160269364254230481750002787739297806358445521092685833263702150707191892156541978652974951266381183914419279785908339327350813111338102857 : Int) * 1099511627776 < ((1109344620454 : Int)+1) * 731959824268231155645960461752533275215165176747141947299685501941234038010213714733274001619665921211120830535615466566870928955452843005763712974848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536479686405905840999681089369665065891810952985518718247210289755148676789338208966533221876646758758110120680706011993085709852385843352972866398155479406208213843967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) + ((q11EdgeS000G022082P04LogK : Rat) * L2.lo))) = N3.frac (1109344620454) 1099511627776 := root129_rdn_cert (1109344620454 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6587638418414080400813644155772799476936486590724277525697169517471106342091923432599466014576993290900087474820539199101838360599075587051873416773632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109344621958 : Int)-1) * 6587638418414080400813644155772799476936486590724277525697169517471106342091923432599466014576993290900087474820539199101838360599075587051873416773632000000000000000000000 < (6646552038428597579302109609628540172838302488186120543362026576899559688715152605203487787185702834309153742407188621052099852933074224337522066066044598387139217138191727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5540819840900671760149473218376293339368973716057562009079540858359382063489548860104323782591583718148347090330700918832497227449122415232615408617800859539502090946609151 rfl
  have hInt119 : (6646552038428597579302109609628540172838302488186120543362026576899559688715152605203487787185702834309153742407188621052099852933074224337522066066044598387139217138191727 : Int) * 1099511627776 ≤ (1109344621958 : Int) * 6587638418414080400813644155772799476936486590724277525697169517471106342091923432599466014576993290900087474820539199101838360599075587051873416773632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1046818577513408640664170937396506137567512874666715516617628659111724278602374572495142231985409572751740384489838280269341133149953171819258008155831140460497909053390848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) + ((q11EdgeS000G022082P04LogUp - q11EdgeS000G022082P04LogDown) / q11EdgeS000G022082P04LogDown)) + ((q11EdgeS000G022082P04LogK : Rat) * L2.hi))) = N3.frac (1109344621958) 1099511627776 := root129_rup_cert (1109344621958 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082P04LogPositive.lo = N3.frac (554672310227) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G022082P04LogPositive.hi = N3.frac (554672310979) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109344620454 : Int) * 549755813888 = (554672310227 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) + ((q11EdgeS000G022082P04LogK : Rat) * L2.lo))) = q11EdgeS000G022082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109344621958 : Int) * 549755813888 = (554672310979 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082P04LogY * q11EdgeS000G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P04LogY) * q11EdgeS000G022082P04LogP6) / ((1 : Rat) - (q11EdgeS000G022082P04LogY ^ 2))))) + ((q11EdgeS000G022082P04LogUp - q11EdgeS000G022082P04LogDown) / q11EdgeS000G022082P04LogDown)) + ((q11EdgeS000G022082P04LogK : Rat) * L2.hi))) = q11EdgeS000G022082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082P04LogValue : QI := ⟨((554672310227 : Rat) / 549755813888), ((554672310979 : Rat) / 549755813888)⟩
theorem q11EdgeS000G022082P04LogValue_exact : logI q11EdgeS000G022082P04LogArgument = q11EdgeS000G022082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P04LogArgument q11EdgeS000G022082P04LogK q11EdgeS000G022082P04LogPositive q11EdgeS000G022082P04LogValue q11EdgeS000G022082P04LogK_exact q11EdgeS000G022082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P04LogArgument = N3.frac (68608369899611681409080446357483055403007081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (68608369899611681409080446357483055403007081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68608369899611681409080446357483055403007080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P04LogPositive.lo = N3.frac (554672310227) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G022082P04LogPositive.hi = N3.frac (554672310979) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G022082P04LogValue.lo = N3.frac (554672310227) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G022082P04LogValue.hi = N3.frac (554672310979) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554672310227 : Int) * 549755813888 = (554672310227 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G022082P04LogPositive.lo = q11EdgeS000G022082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554672310979 : Int) * 549755813888 = (554672310979 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G022082P04LogPositive.hi = q11EdgeS000G022082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P04AtanMagnitude : Rat := ((8280659273728515513491 : Rat) / 197615515650000000000)
def q11EdgeS000G022082P04AtanReduced : Rat := ((197615515650000000000 : Rat) / 8280659273728515513491)
def q11EdgeS000G022082P04AtanRatio : Rat := ((197615515650000000000 : Rat) / 8280659273728515513491)
def q11EdgeS000G022082P04AtanDown : Rat := ((3279940493 : Rat) / 137438953472)
def q11EdgeS000G022082P04AtanUp : Rat := ((26239523945 : Rat) / 1099511627776)
def q11EdgeS000G022082P04AtanIndex : Nat := 0
theorem q11EdgeS000G022082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P04AtanArgument = q11EdgeS000G022082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P04AtanArgument = N3.frac (8280659273728515513491) (197615515650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (0 : Int) * 197615515650000000000 ≤ (8280659273728515513491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280659273728515513491 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P04AtanMagnitude = N3.frac (8280659273728515513491) (197615515650000000000) := rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280659273728515513491 : Int) * 197615515650000000000 = (8280659273728515513491 : Int) * 197615515650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082P04AtanArgument = q11EdgeS000G022082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P04AtanMagnitude = q11EdgeS000G022082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P04AtanMagnitude = N3.frac (8280659273728515513491) (197615515650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (1 : Int) * 197615515650000000000 < (8280659273728515513491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8083043758078515513490 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197615515650000000000 * (8280659273728515513491 : Int) = (197615515650000000000 : Int) * 1 * (8280659273728515513491 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P04AtanMagnitude) = N3.frac (197615515650000000000) (8280659273728515513491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P04AtanReduced = N3.frac (197615515650000000000) (8280659273728515513491) := rfl
  have hInt14 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197615515650000000000 : Int) * 8280659273728515513491 = (197615515650000000000 : Int) * 8280659273728515513491 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P04AtanMagnitude) = q11EdgeS000G022082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P04AtanIndex_exact : atIdx q11EdgeS000G022082P04AtanReduced = q11EdgeS000G022082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P04AtanReduced = N3.frac (197615515650000000000) (8280659273728515513491) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8280659273728515513491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8280659273728515513490 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197615515650000000000 : Int) * 8 < (1 : Int) * 8280659273728515513491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6699735148528515513490 rfl
  have hBridge13 : q11EdgeS000G022082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P04AtanIndex]
theorem q11EdgeS000G022082P04AtanRatio_exact : (q11EdgeS000G022082P04AtanReduced - (q11EdgeS000G022082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P04AtanReduced * ((q11EdgeS000G022082P04AtanIndex : Rat) / 4)) = q11EdgeS000G022082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P04AtanReduced = N3.frac (197615515650000000000) (8280659273728515513491) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197615515650000000000 : Int) * 1 - (0 : Int) * 8280659273728515513491) * (8280659273728515513491 : Int) = (197615515650000000000 : Int) * 8280659273728515513491 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P04AtanReduced - ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (197615515650000000000) (8280659273728515513491) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197615515650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8280659273728515513491 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P04AtanReduced * ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P04AtanReduced * ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197615515650000000000 : Int) * 1 * (8280659273728515513491 : Int) = (197615515650000000000 : Int) * 8280659273728515513491 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P04AtanReduced - ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P04AtanReduced * ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197615515650000000000) (8280659273728515513491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P04AtanRatio = N3.frac (197615515650000000000) (8280659273728515513491) := rfl
  have hInt35 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8280659273728515513491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197615515650000000000 : Int) * 8280659273728515513491 = (197615515650000000000 : Int) * 8280659273728515513491 := rfl
  have hBridge38 : ((q11EdgeS000G022082P04AtanReduced - ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P04AtanReduced * ((q11EdgeS000G022082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P04AtanDown_exact : rdn q11EdgeS000G022082P04AtanRatio = q11EdgeS000G022082P04AtanDown := by
  have hBridge1 : q11EdgeS000G022082P04AtanRatio = N3.frac (197615515650000000000) (8280659273728515513491) := rfl
  have hInt2 : 0 < (8280659273728515513491 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26239523944 : Int) * 8280659273728515513491 ≤ (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1020069722577450471496 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 < ((26239523944 : Int)+1) * 8280659273728515513491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7260589551151065041994 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P04AtanRatio) = N3.frac (26239523944) 1099511627776 := root129_rdn_cert (26239523944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26239523944 : Int) * 137438953472 = (3279940493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P04AtanRatio) = q11EdgeS000G022082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P04AtanUp_exact : rup q11EdgeS000G022082P04AtanRatio = q11EdgeS000G022082P04AtanUp := by
  have hBridge1 : q11EdgeS000G022082P04AtanRatio = N3.frac (197615515650000000000) (8280659273728515513491) := rfl
  have hInt2 : 0 < (8280659273728515513491 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26239523945 : Int)-1) * 8280659273728515513491 < (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020069722577450471495 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 ≤ (26239523945 : Int) * 8280659273728515513491 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7260589551151065041995 rfl
  have hBridge5 : (rup q11EdgeS000G022082P04AtanRatio) = N3.frac (26239523945) 1099511627776 := root129_rup_cert (26239523945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P04AtanUp = N3.frac (26239523945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26239523945 : Int) * 1099511627776 = (26239523945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P04AtanRatio) = q11EdgeS000G022082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P04AtanH0 : Rat := ((8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G022082P04AtanH1 : Rat := ((146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G022082P04AtanH2 : Rat := ((4668911501242703818973555963960593703852115217311377221703074820648797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G022082P04AtanH3 : Rat := ((35308740280409495085040899274618706599028928175 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G022082P04AtanH4 : Rat := ((207687303159525799655183 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G022082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P04AtanP1 : Rat := ((10758009637621083049 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G022082P04AtanP2 : Rat := ((115734771363148106622424430579755136401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G022082P04AtanP3 : Rat := ((1245075785732619862375887456780875711618770654226343966649 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G022082P04AtanP4 : Rat := ((13394537302480167049936297219358458468632289580122033976045371043342115232801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G022082P04AtanP5 : Rat := ((144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G022082P04AtanP6 : Rat := ((1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G022082P04AtanH6_exact : hsum (-q11EdgeS000G022082P04AtanDown ^ 2) 6 0 = q11EdgeS000G022082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge8 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (-10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P04AtanH5_exact : hsum (-q11EdgeS000G022082P04AtanDown ^ 2) 5 1 = q11EdgeS000G022082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge8 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (-10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10758009637621083049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH6)) = q11EdgeS000G022082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P04AtanDown ^ 2) 5 0 q11EdgeS000G022082P04AtanH6 q11EdgeS000G022082P04AtanH5 q11EdgeS000G022082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fd3c3efd6aa4f1ce : q11EdgeS000G022082P04AtanH4 = N3.frac (207687303159525799655183) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanH4_exact : hsum (-q11EdgeS000G022082P04AtanDown ^ 2) 4 2 = q11EdgeS000G022082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge8 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (-10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P04AtanH4 = N3.frac (207687303159525799655183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fd3c3efd6aa4f1ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10758009637621083049 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-10758009637621083049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH5) = N3.frac (-10758009637621083049) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-10758009637621083049 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207687303159525799655183 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH5)) = N3.frac (207687303159525799655183) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207687303159525799655183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207687303159525799655183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH5)) = q11EdgeS000G022082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P04AtanDown ^ 2) 4 1 q11EdgeS000G022082P04AtanH5 q11EdgeS000G022082P04AtanH4 q11EdgeS000G022082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ea51eed6d117b51b : q11EdgeS000G022082P04AtanH3 = N3.frac (35308740280409495085040899274618706599028928175) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanH3_exact : hsum (-q11EdgeS000G022082P04AtanDown ^ 2) 3 3 = q11EdgeS000G022082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge8 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (-10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P04AtanH3 = N3.frac (35308740280409495085040899274618706599028928175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ea51eed6d117b51b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P04AtanH4 = N3.frac (207687303159525799655183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fd3c3efd6aa4f1ce
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10758009637621083049 : Int) * (207687303159525799655183 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2234302009001710164525495608042575206292967 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH4) = N3.frac (-2234302009001710164525495608042575206292967) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2234302009001710164525495608042575206292967 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35308740280409495085040899274618706599028928175 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH4)) = N3.frac (35308740280409495085040899274618706599028928175) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35308740280409495085040899274618706599028928175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35308740280409495085040899274618706599028928175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH4)) = q11EdgeS000G022082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P04AtanDown ^ 2) 3 2 q11EdgeS000G022082P04AtanH4 q11EdgeS000G022082P04AtanH3 q11EdgeS000G022082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_501dd61cffe74896 : q11EdgeS000G022082P04AtanH2 = N3.frac (4668911501242703818973555963960593703852115217311377221703074820648797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanH2_exact : hsum (-q11EdgeS000G022082P04AtanDown ^ 2) 2 4 = q11EdgeS000G022082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge8 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (-10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P04AtanH2 = N3.frac (4668911501242703818973555963960593703852115217311377221703074820648797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_501dd61cffe74896
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P04AtanH3 = N3.frac (35308740280409495085040899274618706599028928175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ea51eed6d117b51b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10758009637621083049 : Int) * (35308740280409495085040899274618706599028928175 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-379851768228905090500879973111462071104010778755392129625131005575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH3) = N3.frac (-379851768228905090500879973111462071104010778755392129625131005575) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-379851768228905090500879973111462071104010778755392129625131005575 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668911501242703818973555963960593703852115217311377221703074820648797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH3)) = N3.frac (4668911501242703818973555963960593703852115217311377221703074820648797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668911501242703818973555963960593703852115217311377221703074820648797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668911501242703818973555963960593703852115217311377221703074820648797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH3)) = q11EdgeS000G022082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P04AtanDown ^ 2) 2 3 q11EdgeS000G022082P04AtanH3 q11EdgeS000G022082P04AtanH2 q11EdgeS000G022082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f065e0bd915f634d : q11EdgeS000G022082P04AtanH1 = N3.frac (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanH1_exact : hsum (-q11EdgeS000G022082P04AtanDown ^ 2) 1 5 = q11EdgeS000G022082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge8 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (-10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P04AtanH1 = N3.frac (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f065e0bd915f634d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P04AtanH2 = N3.frac (4668911501242703818973555963960593703852115217311377221703074820648797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_501dd61cffe74896
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10758009637621083049 : Int) * (4668911501242703818973555963960593703852115217311377221703074820648797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-50228194927568926951157204285338931942751359184108820145091012220316299400740371998942053 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH2) = N3.frac (-50228194927568926951157204285338931942751359184108820145091012220316299400740371998942053) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-50228194927568926951157204285338931942751359184108820145091012220316299400740371998942053 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH2)) = N3.frac (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH2)) = q11EdgeS000G022082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P04AtanDown ^ 2) 1 4 q11EdgeS000G022082P04AtanH2 q11EdgeS000G022082P04AtanH1 q11EdgeS000G022082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c6cc62baea9dba41 : q11EdgeS000G022082P04AtanH0 = N3.frac (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanH0_exact : hsum (-q11EdgeS000G022082P04AtanDown ^ 2) 0 6 = q11EdgeS000G022082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge8 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (-10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P04AtanH0 = N3.frac (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c6cc62baea9dba41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P04AtanH1 = N3.frac (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f065e0bd915f634d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10758009637621083049 : Int) * (146998306346718145425552265927766647068960123308575664272651297675549083777265128105615056027 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-1581409196391970228114514499802627738886326933044461987632765397347771377816475247365786589195971925216554986323 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH1) = N3.frac (-1581409196391970228114514499802627738886326933044461987632765397347771377816475247365786589195971925216554986323) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-1581409196391970228114514499802627738886326933044461987632765397347771377816475247365786589195971925216554986323 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH1)) = N3.frac (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P04AtanDown ^ 2)) * q11EdgeS000G022082P04AtanH1)) = q11EdgeS000G022082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P04AtanDown ^ 2) 0 5 q11EdgeS000G022082P04AtanH1 q11EdgeS000G022082P04AtanH0 q11EdgeS000G022082P04AtanH1_exact hBridge33
theorem q11EdgeS000G022082P04AtanP0_exact : (q11EdgeS000G022082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aedd0131ff52082b : q11EdgeS000G022082P04AtanP1 = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanP1_exact : (q11EdgeS000G022082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P04AtanP1 = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_aedd0131ff52082b
  have hBridge2 : q11EdgeS000G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge10 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10758009637621083049 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04AtanP0 * (q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10758009637621083049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (10758009637621083049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P04AtanP0 * (q11EdgeS000G022082P04AtanDown ^ 2)) = q11EdgeS000G022082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04AtanDown ^ 2) 0 q11EdgeS000G022082P04AtanP0 q11EdgeS000G022082P04AtanP1 q11EdgeS000G022082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1a090a8a4ad1a8f : q11EdgeS000G022082P04AtanP2 = N3.frac (115734771363148106622424430579755136401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanP2_exact : (q11EdgeS000G022082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P04AtanP2 = N3.frac (115734771363148106622424430579755136401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f1a090a8a4ad1a8f
  have hBridge2 : q11EdgeS000G022082P04AtanP1 = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_aedd0131ff52082b
  have hBridge3 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge10 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10758009637621083049 : Int) * (10758009637621083049 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (115734771363148106622424430579755136401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04AtanP1 * (q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (115734771363148106622424430579755136401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115734771363148106622424430579755136401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (115734771363148106622424430579755136401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P04AtanP1 * (q11EdgeS000G022082P04AtanDown ^ 2)) = q11EdgeS000G022082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04AtanDown ^ 2) 1 q11EdgeS000G022082P04AtanP1 q11EdgeS000G022082P04AtanP2 q11EdgeS000G022082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4c9bb7b55549ebff : q11EdgeS000G022082P04AtanP3 = N3.frac (1245075785732619862375887456780875711618770654226343966649) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanP3_exact : (q11EdgeS000G022082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P04AtanP3 = N3.frac (1245075785732619862375887456780875711618770654226343966649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4c9bb7b55549ebff
  have hBridge2 : q11EdgeS000G022082P04AtanP2 = N3.frac (115734771363148106622424430579755136401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f1a090a8a4ad1a8f
  have hBridge3 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge10 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115734771363148106622424430579755136401 : Int) * (10758009637621083049 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1245075785732619862375887456780875711618770654226343966649 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04AtanP2 * (q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (1245075785732619862375887456780875711618770654226343966649) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1245075785732619862375887456780875711618770654226343966649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1245075785732619862375887456780875711618770654226343966649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P04AtanP2 * (q11EdgeS000G022082P04AtanDown ^ 2)) = q11EdgeS000G022082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04AtanDown ^ 2) 2 q11EdgeS000G022082P04AtanP2 q11EdgeS000G022082P04AtanP3 q11EdgeS000G022082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7033a1e303d30d91 : q11EdgeS000G022082P04AtanP4 = N3.frac (13394537302480167049936297219358458468632289580122033976045371043342115232801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanP4_exact : (q11EdgeS000G022082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P04AtanP4 = N3.frac (13394537302480167049936297219358458468632289580122033976045371043342115232801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7033a1e303d30d91
  have hBridge2 : q11EdgeS000G022082P04AtanP3 = N3.frac (1245075785732619862375887456780875711618770654226343966649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4c9bb7b55549ebff
  have hBridge3 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge10 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1245075785732619862375887456780875711618770654226343966649 : Int) * (10758009637621083049 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (13394537302480167049936297219358458468632289580122033976045371043342115232801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04AtanP3 * (q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (13394537302480167049936297219358458468632289580122033976045371043342115232801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13394537302480167049936297219358458468632289580122033976045371043342115232801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (13394537302480167049936297219358458468632289580122033976045371043342115232801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P04AtanP3 * (q11EdgeS000G022082P04AtanDown ^ 2)) = q11EdgeS000G022082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04AtanDown ^ 2) 3 q11EdgeS000G022082P04AtanP3 q11EdgeS000G022082P04AtanP4 q11EdgeS000G022082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c60ed3a004c8ee8 : q11EdgeS000G022082P04AtanP5 = N3.frac (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanP5_exact : (q11EdgeS000G022082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P04AtanP5 = N3.frac (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2c60ed3a004c8ee8
  have hBridge2 : q11EdgeS000G022082P04AtanP4 = N3.frac (13394537302480167049936297219358458468632289580122033976045371043342115232801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7033a1e303d30d91
  have hBridge3 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge10 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13394537302480167049936297219358458468632289580122033976045371043342115232801 : Int) * (10758009637621083049 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04AtanP4 * (q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P04AtanP4 * (q11EdgeS000G022082P04AtanDown ^ 2)) = q11EdgeS000G022082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04AtanDown ^ 2) 4 q11EdgeS000G022082P04AtanP4 q11EdgeS000G022082P04AtanP5 q11EdgeS000G022082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ebf39e3374aaf1c : q11EdgeS000G022082P04AtanP6 = N3.frac (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanP6_exact : (q11EdgeS000G022082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P04AtanP6 = N3.frac (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9ebf39e3374aaf1c
  have hBridge2 : q11EdgeS000G022082P04AtanP5 = N3.frac (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2c60ed3a004c8ee8
  have hBridge3 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3279940493 : Int) * (3279940493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10758009637621083049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P04AtanDown ^ 2) = (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanDown) := pow_two q11EdgeS000G022082P04AtanDown
  have hBridge10 : (q11EdgeS000G022082P04AtanDown ^ 2) = N3.frac (10758009637621083049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144098561391556741192353163135358369895779806721965538422610651487439072372372888582134389890249 : Int) * (10758009637621083049 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P04AtanP5 * (q11EdgeS000G022082P04AtanDown ^ 2)) = N3.frac (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P04AtanP5 * (q11EdgeS000G022082P04AtanDown ^ 2)) = q11EdgeS000G022082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P04AtanDown ^ 2) 5 q11EdgeS000G022082P04AtanP5 q11EdgeS000G022082P04AtanP6 q11EdgeS000G022082P04AtanP5_exact hBridge19
def q11EdgeS000G022082P04AtanSeries : QI := ⟨((6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Rat) / (45045 * 2 ^ 481)), ((6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G022082P04AtanShifted : QI := ⟨((6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Rat) / (45045 * 2 ^ 481)), ((6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G022082P04AtanPositive : QI := ⟨((8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G022082P04AtanValue : QI := ⟨((1700874281881 : Rat) / 1099511627776), ((1700874281883 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_12196aa3c663ed15 : q11EdgeS000G022082P04AtanSeries.lo = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_291fd5615ba045b8 : q11EdgeS000G022082P04AtanSeries.hi = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanSeries_exact : atser q11EdgeS000G022082P04AtanRatio = q11EdgeS000G022082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P04AtanRatio q11EdgeS000G022082P04AtanDown q11EdgeS000G022082P04AtanUp q11EdgeS000G022082P04AtanH0 q11EdgeS000G022082P04AtanP6 q11EdgeS000G022082P04AtanSeries
    q11EdgeS000G022082P04AtanDown_exact q11EdgeS000G022082P04AtanUp_exact q11EdgeS000G022082P04AtanH0_exact q11EdgeS000G022082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P04AtanDown = N3.frac (3279940493) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G022082P04AtanUp = N3.frac (26239523945) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P04AtanH0 = N3.frac (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c6cc62baea9dba41
  have hBridge7 : q11EdgeS000G022082P04AtanP6 = N3.frac (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9ebf39e3374aaf1c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3279940493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3279940493 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3279940493 : Int) * (8331423441298412135640224959804251439314415465801499770461148768154375003172832619512792451519704949424573849457837 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (27326573109444070460288982325291261649360883444907795797265727127966603448013577186251269893244219651030176818105645672493641 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanH0) = N3.frac (27326573109444070460288982325291261649360883444907795797265727127966603448013577186251269893244219651030176818105645672493641) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3279940493 : Int) * (1550213712217700726045231943393869076832312622427443376523848219277159598998023032194894049473943428130403624289201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (5084608727506685442711256000714635033042830341134791485125215354593098958777257970242675660714332398316146131740108702516093 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanP6) = N3.frac (5084608727506685442711256000714635033042830341134791485125215354593098958777257970242675660714332398316146131740108702516093) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5084608727506685442711256000714635033042830341134791485125215354593098958777257970242675660714332398316146131740108702516093 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (5084608727506685442711256000714635033042830341134791485125215354593098958777257970242675660714332398316146131740108702516093 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanP6) / (13 : Rat)) = N3.frac (5084608727506685442711256000714635033042830341134791485125215354593098958777257970242675660714332398316146131740108702516093) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((27326573109444070460288982325291261649360883444907795797265727127966603448013577186251269893244219651030176818105645672493641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (5084608727506685442711256000714635033042830341134791485125215354593098958777257970242675660714332398316146131740108702516093 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanH0) - ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanP6) / (13 : Rat))) = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((27326573109444070460288982325291261649360883444907795797265727127966603448013577186251269893244219651030176818105645672493641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (5084608727506685442711256000714635033042830341134791485125215354593098958777257970242675660714332398316146131740108702516093 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6710396833073732214363774786179097001923554766123816705045966346423081091243037825299805236389396249092974853801980613022645843150118583599815833317 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanH0) + ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanP6) / (13 : Rat))) = N3.frac (6710396833073732214363774786179097001923554766123816705045966346423081091243037825299805236389396249092974853801980613022645843150118583599815833317) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26239523945 : Int) * 137438953472 - (3279940493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G022082P04AtanUp - q11EdgeS000G022082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6710396833073732214363774786179097001923554766123816705045966346423081091243037825299805236389396249092974853801980613022645843150118583599815833317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanH0) + ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P04AtanUp - q11EdgeS000G022082P04AtanDown)) = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P04AtanSeries.lo = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12196aa3c663ed15
  have hBridge52 : q11EdgeS000G022082P04AtanSeries.hi = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_291fd5615ba045b8
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanH0) - ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanP6) / (13 : Rat))) = q11EdgeS000G022082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanH0) + ((q11EdgeS000G022082P04AtanDown * q11EdgeS000G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P04AtanUp - q11EdgeS000G022082P04AtanDown)) = q11EdgeS000G022082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9cc2f027c8bf050 : q11EdgeS000G022082P04AtanShifted.lo = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33e05cdc4efc31d3 : q11EdgeS000G022082P04AtanShifted.hi = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanShifted_exact : atanS q11EdgeS000G022082P04AtanReduced = q11EdgeS000G022082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P04AtanReduced q11EdgeS000G022082P04AtanRatio q11EdgeS000G022082P04AtanIndex q11EdgeS000G022082P04AtanSeries q11EdgeS000G022082P04AtanShifted
    q11EdgeS000G022082P04AtanIndex_exact q11EdgeS000G022082P04AtanRatio_exact q11EdgeS000G022082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P04AtanSeries.lo = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12196aa3c663ed15
  have hBridge5 : q11EdgeS000G022082P04AtanSeries.hi = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_291fd5615ba045b8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P04AtanSeries.lo) = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P04AtanSeries.hi) = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P04AtanShifted.lo = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9cc2f027c8bf050
  have hBridge17 : q11EdgeS000G022082P04AtanShifted.hi = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_33e05cdc4efc31d3
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P04AtanSeries.lo) = q11EdgeS000G022082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P04AtanSeries.hi) = q11EdgeS000G022082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b1e313573121ffef : q11EdgeS000G022082P04AtanPositive.lo = N3.frac (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc8c37e94333fcc9 : q11EdgeS000G022082P04AtanPositive.hi = N3.frac (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P04AtanPositive_exact : atanP q11EdgeS000G022082P04AtanMagnitude = q11EdgeS000G022082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P04AtanMagnitude q11EdgeS000G022082P04AtanReduced q11EdgeS000G022082P04AtanShifted q11EdgeS000G022082P04AtanPositive
    q11EdgeS000G022082P04AtanReduced_exact q11EdgeS000G022082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P04AtanMagnitude = N3.frac (8280659273728515513491) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (1 : Int) * 197615515650000000000 < (8280659273728515513491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8083043758078515513490 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P04AtanShifted.lo = N3.frac (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9cc2f027c8bf050
  have hBridge24 : q11EdgeS000G022082P04AtanShifted.hi = N3.frac (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_33e05cdc4efc31d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (6710396833329516982612959257935302399785391986826627447953468237246360200790630768526899060266179654400798914822953642598850999283056600243260733157 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P04AtanShifted.hi) = N3.frac (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (6710396833073732214328538447697475671805565762038864284266979532159016986251120082892475060605069851359193111473230289502314950457159630291379308827 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P04AtanShifted.lo) = N3.frac (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P04AtanPositive.lo = N3.frac (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b1e313573121ffef
  have hBridge46 : q11EdgeS000G022082P04AtanPositive.hi = N3.frac (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc8c37e94333fcc9
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P04AtanShifted.hi) = q11EdgeS000G022082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P04AtanShifted.lo) = q11EdgeS000G022082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P04AtanValue_exact : atanI q11EdgeS000G022082P04AtanArgument = q11EdgeS000G022082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P04AtanArgument q11EdgeS000G022082P04AtanMagnitude q11EdgeS000G022082P04AtanPositive q11EdgeS000G022082P04AtanValue
    q11EdgeS000G022082P04AtanMagnitude_exact q11EdgeS000G022082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P04AtanArgument = N3.frac (8280659273728515513491) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (0 : Int) * 197615515650000000000 ≤ (8280659273728515513491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280659273728515513491 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P04AtanPositive.lo = N3.frac (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b1e313573121ffef
  have hBridge10 : q11EdgeS000G022082P04AtanPositive.hi = N3.frac (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc8c37e94333fcc9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700874281881 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 229287067916653511293331895819708589729712002379966455554297222968606866825256239736647739869968384979332476362005368417935512094257837825948217393967892858404864 rfl
  have hInt13 : (8298067741621791483337783687428949660705826119568151870314802920313259231803200174971302790163100825019511183146235788616883865393363731536472152093510238971606639 : Int) * 1099511627776 < ((1700874281881 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5134908315116483621831364729547767920983697548719567597883917088490929493920606429571792980211170067203223832855972587527096762704079748066608582606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P04AtanPositive.lo) = N3.frac (1700874281881) 1099511627776 := root129_rdn_cert (1700874281881 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700874281883 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 229287098145589075023765359764543327397214156114632203431373570543681575253498539610877541415307131625637012847433228451366740303238844120354523411404597911093247 rfl
  have hInt17 : (8298067741626670190645420185779620769497285521594291986550744706859027578006890092308676002966225695827631866577378086581084459150030574631014387753581333639350673 : Int) * 1099511627776 ≤ (1700874281883 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5134908284887548058100931265602933183316195394984901850006840740915854785492364129697563178665831320556919296370544727493665534495098741772202276588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G022082P04AtanPositive.hi) = N3.frac (1700874281883) 1099511627776 := root129_rup_cert (1700874281883 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P04AtanValue.lo = N3.frac (1700874281881) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082P04AtanValue.hi = N3.frac (1700874281883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700874281881 : Int) * 1099511627776 = (1700874281881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P04AtanPositive.lo) = q11EdgeS000G022082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700874281883 : Int) * 1099511627776 = (1700874281883 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P04AtanPositive.hi) = q11EdgeS000G022082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P04 : EV := ⟨⟨((-834853239637 : Rat) / 1099511627776), ((-834853238391 : Rat) / 1099511627776)⟩, ⟨((554672310227 : Rat) / 1099511627776), ((554672310979 : Rat) / 1099511627776)⟩, ⟨((1700874281881 : Rat) / 1099511627776), ((1700874281883 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082P04AtU_exact : edge q11EdgeS000G022082P04U q11EdgeS000G022082Y = q11EdgeS000G022082P04 := by
  refine q11Edge082_exact q11EdgeS000G022082P04U q11EdgeS000G022082Y q11EdgeS000G022082P04LogArgument q11EdgeS000G022082P04AtanArgument q11EdgeS000G022082P04LogValue q11EdgeS000G022082P04AtanValue q11EdgeS000G022082P04
    q11EdgeS000G022082P04LogArgument_exact q11EdgeS000G022082P04AtanArgument_exact q11EdgeS000G022082P04LogValue_exact q11EdgeS000G022082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P04U = N3.frac (8280659273728515513491) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (8280659273728515513491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280659273728515513491 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P04LogValue.lo = N3.frac (554672310227) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G022082P04LogValue.hi = N3.frac (554672310979) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554672310227 : Int) * (1099511627776 : Int) = (554672310227 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.lo) = N3.frac (554672310227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554672310979 : Int) * (1099511627776 : Int) = (554672310979 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.hi) = N3.frac (554672310979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P04AtanValue.lo = N3.frac (1700874281881) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082P04AtanValue.hi = N3.frac (1700874281883) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554672310227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544839317549 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544839317549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8280659273728515513491 : Int) * (-544839317549 : Int) * (5499195712891510725453723729920000 : Int) = (-4511628747554042377071295742553559 : Int) * 5001489364887230045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4511628747554042377071295742553559) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1700874281881 : Int) * (8592493301392985508521443328 : Int) = (525186169171464479590078125 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.lo) = N3.frac (525186169171464479590078125) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4511628747554042377071295742553559 : Int) * 8592493301392985508521443328 + (525186169171464479590078125 : Int) * 5499195712891510725453723729920000) * (5499195712891510725453723729920000 : Int) = (-4175509599284305110133645742553559 : Int) * 5499195712891510725453723729920000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.lo)) = N3.frac (-4175509599284305110133645742553559) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554672310979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544839316797 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544839316797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8280659273728515513491 : Int) * (-544839316797 : Int) * (5499195712891510725453723729920000 : Int) = (-4511628741326986603227452076408327 : Int) * 5001489364887230045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4511628741326986603227452076408327) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1700874281883 : Int) * (8592493301392985508521443328 : Int) = (525186169172082028076484375 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.hi) = N3.frac (525186169172082028076484375) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4511628741326986603227452076408327 : Int) * 8592493301392985508521443328 + (525186169172082028076484375 : Int) * 5499195712891510725453723729920000) * (5499195712891510725453723729920000 : Int) = (-4175509593056854105258502076408327 : Int) * 5499195712891510725453723729920000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.hi)) = N3.frac (-4175509593056854105258502076408327) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499195712891510725453723729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-834853239637 : Int) * 5499195712891510725453723729920000 ≤ (-4175509599284305110133645742553559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1979657608093549348499339886985216 rfl
  have hInt80 : (-4175509599284305110133645742553559 : Int) * 1099511627776 < ((-834853239637 : Int)+1) * 5499195712891510725453723729920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3519538104797961376954383842934783 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.lo))) = N3.frac (-834853239637) 1099511627776 := root129_rdn_cert (-834853239637 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499195712891510725453723729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-834853238391 : Int)-1) * 5499195712891510725453723729920000 < (-4175509593056854105258502076408327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2635786323718820163813635677749247 rfl
  have hInt84 : (-4175509593056854105258502076408327 : Int) * 1099511627776 ≤ (-834853238391 : Int) * 5499195712891510725453723729920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2863409389172690561640088052170752 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.hi))) = N3.frac (-834853238391) 1099511627776 := root129_rup_cert (-834853238391 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P04.g.lo = N3.frac (-834853239637) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-834853239637 : Int) * 1099511627776 = (-834853239637 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.lo))) = q11EdgeS000G022082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P04.g.hi = N3.frac (-834853238391) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-834853238391 : Int) * 1099511627776 = (-834853238391 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P04AtanValue.hi))) = q11EdgeS000G022082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P04.l.lo = N3.frac (554672310227) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554672310227 : Int) * 1099511627776 = (554672310227 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.lo) = q11EdgeS000G022082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P04.l.hi = N3.frac (554672310979) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554672310979 : Int) * 1099511627776 = (554672310979 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P04LogValue.hi) = q11EdgeS000G022082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P04.a.lo = N3.frac (1700874281881) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700874281881 : Int) * 1099511627776 = (1700874281881 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082P04AtanValue.lo = q11EdgeS000G022082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P04.a.hi = N3.frac (1700874281883) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700874281883 : Int) * 1099511627776 = (1700874281883 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082P04AtanValue.hi = q11EdgeS000G022082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P04_exact : edge (q11EdgeS000G022082X - pinnedEdge 4) q11EdgeS000G022082Y = q11EdgeS000G022082P04 := by
  rw [q11EdgeS000G022082P04U_exact]
  exact q11EdgeS000G022082P04AtU_exact

end Li2Lean.P0.Q11Data
end
