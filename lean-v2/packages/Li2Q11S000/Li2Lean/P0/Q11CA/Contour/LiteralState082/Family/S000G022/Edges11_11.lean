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
def q11EdgeS000G022082F02U : Rat := ((24535499709612013159741 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082F02LogArgument : Rat := ((602029797892396797481756012138434162783187081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082F02AtanArgument : Rat := ((24535499709612013159741 : Rat) / 197615515650000000000)
theorem q11EdgeS000G022082F02U_exact : q11EdgeS000G022082X + frequencyEdge 2 = q11EdgeS000G022082F02U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 2 + (5 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (24535499709612013159741 : Int) * 5001489364887230045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G022082X + frequencyEdge 2) = N3.frac (24535499709612013159741) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082F02U = N3.frac (24535499709612013159741) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24535499709612013159741 : Int) * 5001489364887230045000 = (24535499709612013159741 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X + frequencyEdge 2) = q11EdgeS000G022082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082F02LogArgument_exact : q11EdgeS000G022082F02U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082F02LogArgument := by
  have hBridge1 : q11EdgeS000G022082F02U = N3.frac (24535499709612013159741) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24535499709612013159741 : Int) * (24535499709612013159741 : Int) * (25014895867080067763764659912750702025000000 : Int) = (601990746000371182086833512138434162783187081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082F02U * q11EdgeS000G022082F02U) = N3.frac (601990746000371182086833512138434162783187081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02U ^ 2) = (q11EdgeS000G022082F02U * q11EdgeS000G022082F02U) := pow_two q11EdgeS000G022082F02U
  have hBridge8 : (q11EdgeS000G022082F02U ^ 2) = N3.frac (601990746000371182086833512138434162783187081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((601990746000371182086833512138434162783187081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (602029797892396797481756012138434162783187081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082F02U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (602029797892396797481756012138434162783187081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082F02LogArgument = N3.frac (602029797892396797481756012138434162783187081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602029797892396797481756012138434162783187081 : Int) * 25014895867080067763764659912750702025000000 = (602029797892396797481756012138434162783187081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082F02U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082F02AtanArgument_exact : q11EdgeS000G022082F02U / q11EdgeS000G022082Y = q11EdgeS000G022082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G022082F02U = N3.frac (24535499709612013159741) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24535499709612013159741 : Int) * 1000297872977446009 * (197615515650000000000 : Int) = (24535499709612013159741 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082F02U / q11EdgeS000G022082Y) = N3.frac (24535499709612013159741) (197615515650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082F02AtanArgument = N3.frac (24535499709612013159741) (197615515650000000000) := rfl
  have hInt10 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24535499709612013159741 : Int) * 197615515650000000000 = (24535499709612013159741 : Int) * 197615515650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082F02U / q11EdgeS000G022082Y) = q11EdgeS000G022082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082F02LogK : Int := 5
def q11EdgeS000G022082F02LogDown : Rat := ((826930739797 : Rat) / 1099511627776)
def q11EdgeS000G022082F02LogUp : Rat := ((413465369899 : Rat) / 549755813888)
def q11EdgeS000G022082F02LogY : Rat := ((-272580887979 : Rat) / 1926442367573)
theorem q11EdgeS000G022082F02LogK_exact : logRed q11EdgeS000G022082F02LogArgument = q11EdgeS000G022082F02LogK := by
  have hBridge1 : q11EdgeS000G022082F02LogArgument = N3.frac (602029797892396797481756012138434162783187081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12371357738684717785546302593428119191012679 : Int) * 602029797892396797481756012138434162783187081 + (297739636361087889835531005773402812679685580 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082F02LogArgument.num = (602029797892396797481756012138434162783187081 : Int) ∧ q11EdgeS000G022082F02LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (-12371357738684717785546302593428119191012679) (297739636361087889835531005773402812679685580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602029797892396797481756012138434162783187081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602029797892396797481756012138434162783187081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602029797892396797481756012138434162783187081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400238333873281084220234558604011232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602029797892396797481756012138434162783187081 : Int) * 1 * (400238333873281084220234558604011232400000000 : Int) = (602029797892396797481756012138434162783187081 : Int) * 25014895867080067763764659912750702025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082F02LogArgument / pow2z (4 : Int)) = N3.frac (602029797892396797481756012138434162783187081) (400238333873281084220234558604011232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400238333873281084220234558604011232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400238333873281084220234558604011232399999999 rfl
  have hInt41 : (4 : Int) * 400238333873281084220234558604011232400000000 < (602029797892396797481756012138434162783187081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205136058184066055564329801999257558749561242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G022082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G022082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602029797892396797481756012138434162783187081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G022082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G022082F02LogDown_exact : rdn (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK) = q11EdgeS000G022082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogArgument = N3.frac (602029797892396797481756012138434162783187081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800476667746562168440469117208022464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602029797892396797481756012138434162783187081 : Int) * 1 * (800476667746562168440469117208022464800000000 : Int) = (602029797892396797481756012138434162783187081 : Int) * 25014895867080067763764659912750702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK) = N3.frac (602029797892396797481756012138434162783187081) (800476667746562168440469117208022464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800476667746562168440469117208022464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826930739797 : Int) * 800476667746562168440469117208022464800000000 ≤ (602029797892396797481756012138434162783187081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423474041325317722642641013090394349843961856 rfl
  have hInt18 : (602029797892396797481756012138434162783187081 : Int) * 1099511627776 < ((826930739797 : Int)+1) * 800476667746562168440469117208022464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377002626421244445797828104117628114956038143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK)) = N3.frac (826930739797) 1099511627776 := root129_rdn_cert (826930739797 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F02LogDown = N3.frac (826930739797) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826930739797 : Int) * 1099511627776 = (826930739797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK)) = q11EdgeS000G022082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F02LogUp_exact : rup (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK) = q11EdgeS000G022082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogArgument = N3.frac (602029797892396797481756012138434162783187081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800476667746562168440469117208022464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602029797892396797481756012138434162783187081 : Int) * 1 * (800476667746562168440469117208022464800000000 : Int) = (602029797892396797481756012138434162783187081 : Int) * 25014895867080067763764659912750702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK) = N3.frac (602029797892396797481756012138434162783187081) (800476667746562168440469117208022464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800476667746562168440469117208022464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826930739798 : Int)-1) * 800476667746562168440469117208022464800000000 < (602029797892396797481756012138434162783187081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423474041325317722642641013090394349843961855 rfl
  have hInt18 : (602029797892396797481756012138434162783187081 : Int) * 1099511627776 ≤ (826930739798 : Int) * 800476667746562168440469117208022464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377002626421244445797828104117628114956038144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK)) = N3.frac (826930739798) 1099511627776 := root129_rup_cert (826930739798 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F02LogUp = N3.frac (413465369899) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826930739798 : Int) * 549755813888 = (413465369899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082F02LogArgument / pow2z q11EdgeS000G022082F02LogK)) = q11EdgeS000G022082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F02LogY_exact : logCoordinate q11EdgeS000G022082F02LogDown = q11EdgeS000G022082F02LogY := by
  have hBridge1 : q11EdgeS000G022082F02LogDown = N3.frac (826930739797) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826930739797 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272580887979 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082F02LogDown - (1 : Rat)) = N3.frac (-272580887979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826930739797 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926442367573 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082F02LogDown + (1 : Rat)) = N3.frac (1926442367573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272580887979 : Int) * 1099511627776 * (1926442367573 : Int) = (-272580887979 : Int) * 1099511627776 * (1926442367573 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082F02LogDown - (1 : Rat)) / (q11EdgeS000G022082F02LogDown + (1 : Rat))) = N3.frac (-272580887979) (1926442367573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082F02LogDown = ((q11EdgeS000G022082F02LogDown - (1 : Rat)) / (q11EdgeS000G022082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082F02LogDown = N3.frac (-272580887979) (1926442367573) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt23 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272580887979 : Int) * 1926442367573 = (-272580887979 : Int) * 1926442367573 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082F02LogDown = q11EdgeS000G022082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082F02LogH0 : Rat := ((272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428 : Rat) / 271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865)
def q11EdgeS000G022082F02LogH1 : Rat := ((73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929 : Rat) / 219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555)
def q11EdgeS000G022082F02LogH2 : Rat := ((3992917900410991267366279500551802236865979323480715073008049340555953752928 : Rat) / 19678720405248730033314787456820581387128545742292519654515019885380468396265)
def q11EdgeS000G022082F02LogH3 : Rat := ((153899212259592333956448008189723906208726985347335 : Rat) / 1060510100193172763097799074982043544569516720394557)
def q11EdgeS000G022082F02LogH4 : Rat := ((41491685215805703381353588 : Rat) / 367406839362446298549122571)
def q11EdgeS000G022082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F02LogP1 : Rat := ((74300340491420146704441 : Rat) / 3711180195580265641910329)
def q11EdgeS000G022082F02LogP2 : Rat := ((5520540597140968207473452206894314633009122481 : Rat) / 13772858444067178741529858116649916163240476888241)
def q11EdgeS000G022082F02LogP3 : Rat := ((410178046064281835879304957834540880976385473040060823336481475638121 : Rat) / 51113559494152545541077370017715795810723495434526025076662389312676541289)
def q11EdgeS000G022082F02LogP4 : Rat := ((30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361 : Rat) / 189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081)
def q11EdgeS000G022082F02LogP5 : Rat := ((2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201 : Rat) / 703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649)
def q11EdgeS000G022082F02LogP6 : Rat := ((168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641 : Rat) / 2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521)
theorem q11EdgeS000G022082F02LogH6_exact : hsum (q11EdgeS000G022082F02LogY ^ 2) 6 0 = q11EdgeS000G022082F02LogH6 := by
  have hBridge1 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt2 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge6 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge8 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082F02LogH5_exact : hsum (q11EdgeS000G022082F02LogY ^ 2) 5 1 = q11EdgeS000G022082F02LogH5 := by
  have hBridge1 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt2 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge6 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge8 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74300340491420146704441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711180195580265641910329 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH6)) = q11EdgeS000G022082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 5 0 q11EdgeS000G022082F02LogH6 q11EdgeS000G022082F02LogH5 q11EdgeS000G022082F02LogH6_exact hBridge32
theorem q11EdgeS000G022082F02LogH4_exact : hsum (q11EdgeS000G022082F02LogY ^ 2) 4 2 = q11EdgeS000G022082F02LogH4 := by
  have hBridge1 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt2 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge6 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge8 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogH4 = N3.frac (41491685215805703381353588) (367406839362446298549122571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40822982151382922061013619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74300340491420146704441 : Int) * (1 : Int) * (40822982151382922061013619 : Int) = (74300340491420146704441 : Int) * 3711180195580265641910329 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH5) = N3.frac (74300340491420146704441) (40822982151382922061013619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40822982151382922061013619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367406839362446298549122571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40822982151382922061013619 + (74300340491420146704441 : Int) * 9) * (367406839362446298549122571 : Int) = (41491685215805703381353588 : Int) * 9 * 40822982151382922061013619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH5)) = N3.frac (41491685215805703381353588) (367406839362446298549122571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367406839362446298549122571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367406839362446298549122571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41491685215805703381353588 : Int) * 367406839362446298549122571 = (41491685215805703381353588 : Int) * 367406839362446298549122571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH5)) = q11EdgeS000G022082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 4 1 q11EdgeS000G022082F02LogH5 q11EdgeS000G022082F02LogH4 q11EdgeS000G022082F02LogH5_exact hBridge32
theorem q11EdgeS000G022082F02LogH3_exact : hsum (q11EdgeS000G022082F02LogY ^ 2) 3 3 = q11EdgeS000G022082F02LogH3 := by
  have hBridge1 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt2 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge6 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge8 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogH3 = N3.frac (153899212259592333956448008189723906208726985347335) (1060510100193172763097799074982043544569516720394557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F02LogH4 = N3.frac (41491685215805703381353588) (367406839362446298549122571) := rfl
  have hInt19 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367406839362446298549122571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151501442884738966156828439283149077795645245770651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74300340491420146704441 : Int) * (41491685215805703381353588 : Int) * (151501442884738966156828439283149077795645245770651 : Int) = (342538482121909685659938415224975487583105653812 : Int) * 3711180195580265641910329 * 367406839362446298549122571 := rfl
  have hBridge23 : ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH4) = N3.frac (342538482121909685659938415224975487583105653812) (151501442884738966156828439283149077795645245770651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151501442884738966156828439283149077795645245770651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1060510100193172763097799074982043544569516720394557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151501442884738966156828439283149077795645245770651 + (342538482121909685659938415224975487583105653812 : Int) * 7) * (1060510100193172763097799074982043544569516720394557 : Int) = (153899212259592333956448008189723906208726985347335 : Int) * 7 * 151501442884738966156828439283149077795645245770651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH4)) = N3.frac (153899212259592333956448008189723906208726985347335) (1060510100193172763097799074982043544569516720394557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060510100193172763097799074982043544569516720394557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1060510100193172763097799074982043544569516720394557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153899212259592333956448008189723906208726985347335 : Int) * 1060510100193172763097799074982043544569516720394557 = (153899212259592333956448008189723906208726985347335 : Int) * 1060510100193172763097799074982043544569516720394557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH4)) = q11EdgeS000G022082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 3 2 q11EdgeS000G022082F02LogH4 q11EdgeS000G022082F02LogH3 q11EdgeS000G022082F02LogH4_exact hBridge32
theorem q11EdgeS000G022082F02LogH2_exact : hsum (q11EdgeS000G022082F02LogY ^ 2) 2 4 = q11EdgeS000G022082F02LogH2 := by
  have hBridge1 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt2 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge6 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge8 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogH2 = N3.frac (3992917900410991267366279500551802236865979323480715073008049340555953752928) (19678720405248730033314787456820581387128545742292519654515019885380468396265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F02LogH3 = N3.frac (153899212259592333956448008189723906208726985347335) (1060510100193172763097799074982043544569516720394557) := rfl
  have hInt19 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060510100193172763097799074982043544569516720394557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3935744081049746006662957491364116277425709148458503930903003977076093679253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74300340491420146704441 : Int) * (153899212259592333956448008189723906208726985347335 : Int) * (3935744081049746006662957491364116277425709148458503930903003977076093679253 : Int) = (11434763872249052140664401837537191888054035004442228421009072695972014735 : Int) * 3711180195580265641910329 * 1060510100193172763097799074982043544569516720394557 := rfl
  have hBridge23 : ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH3) = N3.frac (11434763872249052140664401837537191888054035004442228421009072695972014735) (3935744081049746006662957491364116277425709148458503930903003977076093679253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3935744081049746006662957491364116277425709148458503930903003977076093679253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19678720405248730033314787456820581387128545742292519654515019885380468396265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3935744081049746006662957491364116277425709148458503930903003977076093679253 + (11434763872249052140664401837537191888054035004442228421009072695972014735 : Int) * 5) * (19678720405248730033314787456820581387128545742292519654515019885380468396265 : Int) = (3992917900410991267366279500551802236865979323480715073008049340555953752928 : Int) * 5 * 3935744081049746006662957491364116277425709148458503930903003977076093679253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH3)) = N3.frac (3992917900410991267366279500551802236865979323480715073008049340555953752928) (19678720405248730033314787456820581387128545742292519654515019885380468396265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19678720405248730033314787456820581387128545742292519654515019885380468396265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19678720405248730033314787456820581387128545742292519654515019885380468396265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3992917900410991267366279500551802236865979323480715073008049340555953752928 : Int) * 19678720405248730033314787456820581387128545742292519654515019885380468396265 = (3992917900410991267366279500551802236865979323480715073008049340555953752928 : Int) * 19678720405248730033314787456820581387128545742292519654515019885380468396265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH3)) = q11EdgeS000G022082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 2 3 q11EdgeS000G022082F02LogH3 q11EdgeS000G022082F02LogH2 q11EdgeS000G022082F02LogH3_exact hBridge32
theorem q11EdgeS000G022082F02LogH1_exact : hsum (q11EdgeS000G022082F02LogY ^ 2) 1 5 = q11EdgeS000G022082F02LogH1 := by
  have hBridge1 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt2 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge6 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge8 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogH1 = N3.frac (73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929) (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F02LogH2 = N3.frac (3992917900410991267366279500551802236865979323480715073008049340555953752928) (19678720405248730033314787456820581387128545742292519654515019885380468396265) := rfl
  have hInt19 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19678720405248730033314787456820581387128545742292519654515019885380468396265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73031277442320346276465073375393986973205258509322410616596915772522828034535127531752468645568521185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74300340491420146704441 : Int) * (3992917900410991267366279500551802236865979323480715073008049340555953752928 : Int) * (73031277442320346276465073375393986973205258509322410616596915772522828034535127531752468645568521185 : Int) = (296675159554823091301103338723310300824645831619605374485604458714177825722900195463702305154353248 : Int) * 3711180195580265641910329 * 19678720405248730033314787456820581387128545742292519654515019885380468396265 := rfl
  have hBridge23 : ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH2) = N3.frac (296675159554823091301103338723310300824645831619605374485604458714177825722900195463702305154353248) (73031277442320346276465073375393986973205258509322410616596915772522828034535127531752468645568521185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73031277442320346276465073375393986973205258509322410616596915772522828034535127531752468645568521185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73031277442320346276465073375393986973205258509322410616596915772522828034535127531752468645568521185 + (296675159554823091301103338723310300824645831619605374485604458714177825722900195463702305154353248 : Int) * 3) * (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 : Int) = (73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929 : Int) * 3 * 73031277442320346276465073375393986973205258509322410616596915772522828034535127531752468645568521185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH2)) = N3.frac (73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929) (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929 : Int) * 219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 = (73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929 : Int) * 219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH2)) = q11EdgeS000G022082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 1 4 q11EdgeS000G022082F02LogH2 q11EdgeS000G022082F02LogH1 q11EdgeS000G022082F02LogH2_exact hBridge32
theorem q11EdgeS000G022082F02LogH0_exact : hsum (q11EdgeS000G022082F02LogY ^ 2) 0 6 = q11EdgeS000G022082F02LogH0 := by
  have hBridge1 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt2 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge6 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge8 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F02LogH0 = N3.frac (272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428) (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F02LogH1 = N3.frac (73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929) (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555) := rfl
  have hInt19 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74300340491420146704441 : Int) * (73921302920984815550368383391563917875679196004181226740053729148665361511703828118143575561031580929 : Int) * (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) = (1830792658866194152081146361250039333692804016524088263400589087150494026204761694306293228081171582766521927509547845068563 : Int) * 3711180195580265641910329 * 219093832326961038829395220126181960919615775527967231849790747317568484103605382595257405936705563555 := rfl
  have hBridge23 : ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH1) = N3.frac (1830792658866194152081146361250039333692804016524088263400589087150494026204761694306293228081171582766521927509547845068563) (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 + (1830792658866194152081146361250039333692804016524088263400589087150494026204761694306293228081171582766521927509547845068563 : Int) * 1) * (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) = (272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428 : Int) * 1 * 271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH1)) = N3.frac (272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428) (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428 : Int) * 271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 = (272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428 : Int) * 271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F02LogY ^ 2) * q11EdgeS000G022082F02LogH1)) = q11EdgeS000G022082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 0 5 q11EdgeS000G022082F02LogH1 q11EdgeS000G022082F02LogH0 q11EdgeS000G022082F02LogH1_exact hBridge32
theorem q11EdgeS000G022082F02LogP0_exact : (q11EdgeS000G022082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F02LogP0 := by
  have hBridge1 : q11EdgeS000G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082F02LogP1_exact : (q11EdgeS000G022082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F02LogP1 := by
  have hBridge1 : q11EdgeS000G022082F02LogP1 = N3.frac (74300340491420146704441) (3711180195580265641910329) := rfl
  have hBridge2 : q11EdgeS000G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt4 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge8 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge10 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74300340491420146704441 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1 * 3711180195580265641910329 := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogP0 * (q11EdgeS000G022082F02LogY ^ 2)) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74300340491420146704441 : Int) * 3711180195580265641910329 = (74300340491420146704441 : Int) * 3711180195580265641910329 := rfl
  have hBridge19 : (q11EdgeS000G022082F02LogP0 * (q11EdgeS000G022082F02LogY ^ 2)) = q11EdgeS000G022082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 0 q11EdgeS000G022082F02LogP0 q11EdgeS000G022082F02LogP1 q11EdgeS000G022082F02LogP0_exact hBridge19
theorem q11EdgeS000G022082F02LogP2_exact : (q11EdgeS000G022082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F02LogP2 := by
  have hBridge1 : q11EdgeS000G022082F02LogP2 = N3.frac (5520540597140968207473452206894314633009122481) (13772858444067178741529858116649916163240476888241) := rfl
  have hBridge2 : q11EdgeS000G022082F02LogP1 = N3.frac (74300340491420146704441) (3711180195580265641910329) := rfl
  have hBridge3 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt4 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge8 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge10 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge9.trans hBridge8
  have hInt11 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13772858444067178741529858116649916163240476888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74300340491420146704441 : Int) * (74300340491420146704441 : Int) * (13772858444067178741529858116649916163240476888241 : Int) = (5520540597140968207473452206894314633009122481 : Int) * 3711180195580265641910329 * 3711180195580265641910329 := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogP1 * (q11EdgeS000G022082F02LogY ^ 2)) = N3.frac (5520540597140968207473452206894314633009122481) (13772858444067178741529858116649916163240476888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13772858444067178741529858116649916163240476888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13772858444067178741529858116649916163240476888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5520540597140968207473452206894314633009122481 : Int) * 13772858444067178741529858116649916163240476888241 = (5520540597140968207473452206894314633009122481 : Int) * 13772858444067178741529858116649916163240476888241 := rfl
  have hBridge19 : (q11EdgeS000G022082F02LogP1 * (q11EdgeS000G022082F02LogY ^ 2)) = q11EdgeS000G022082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 1 q11EdgeS000G022082F02LogP1 q11EdgeS000G022082F02LogP2 q11EdgeS000G022082F02LogP1_exact hBridge19
theorem q11EdgeS000G022082F02LogP3_exact : (q11EdgeS000G022082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F02LogP3 := by
  have hBridge1 : q11EdgeS000G022082F02LogP3 = N3.frac (410178046064281835879304957834540880976385473040060823336481475638121) (51113559494152545541077370017715795810723495434526025076662389312676541289) := rfl
  have hBridge2 : q11EdgeS000G022082F02LogP2 = N3.frac (5520540597140968207473452206894314633009122481) (13772858444067178741529858116649916163240476888241) := rfl
  have hBridge3 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt4 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge8 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge10 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge9.trans hBridge8
  have hInt11 : (13772858444067178741529858116649916163240476888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51113559494152545541077370017715795810723495434526025076662389312676541289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5520540597140968207473452206894314633009122481 : Int) * (74300340491420146704441 : Int) * (51113559494152545541077370017715795810723495434526025076662389312676541289 : Int) = (410178046064281835879304957834540880976385473040060823336481475638121 : Int) * 13772858444067178741529858116649916163240476888241 * 3711180195580265641910329 := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogP2 * (q11EdgeS000G022082F02LogY ^ 2)) = N3.frac (410178046064281835879304957834540880976385473040060823336481475638121) (51113559494152545541077370017715795810723495434526025076662389312676541289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51113559494152545541077370017715795810723495434526025076662389312676541289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51113559494152545541077370017715795810723495434526025076662389312676541289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (410178046064281835879304957834540880976385473040060823336481475638121 : Int) * 51113559494152545541077370017715795810723495434526025076662389312676541289 = (410178046064281835879304957834540880976385473040060823336481475638121 : Int) * 51113559494152545541077370017715795810723495434526025076662389312676541289 := rfl
  have hBridge19 : (q11EdgeS000G022082F02LogP2 * (q11EdgeS000G022082F02LogY ^ 2)) = q11EdgeS000G022082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 2 q11EdgeS000G022082F02LogP2 q11EdgeS000G022082F02LogP3 q11EdgeS000G022082F02LogP2_exact hBridge19
theorem q11EdgeS000G022082F02LogP4_exact : (q11EdgeS000G022082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F02LogP4 := by
  have hBridge1 : q11EdgeS000G022082F02LogP4 = N3.frac (30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361) (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081) := rfl
  have hBridge2 : q11EdgeS000G022082F02LogP3 = N3.frac (410178046064281835879304957834540880976385473040060823336481475638121) (51113559494152545541077370017715795810723495434526025076662389312676541289) := rfl
  have hBridge3 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt4 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge8 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge10 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge9.trans hBridge8
  have hInt11 : (51113559494152545541077370017715795810723495434526025076662389312676541289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (410178046064281835879304957834540880976385473040060823336481475638121 : Int) * (74300340491420146704441 : Int) * (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 : Int) = (30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361 : Int) * 51113559494152545541077370017715795810723495434526025076662389312676541289 * 3711180195580265641910329 := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogP3 * (q11EdgeS000G022082F02LogY ^ 2)) = N3.frac (30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361) (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361 : Int) * 189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 = (30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361 : Int) * 189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 := rfl
  have hBridge19 : (q11EdgeS000G022082F02LogP3 * (q11EdgeS000G022082F02LogY ^ 2)) = q11EdgeS000G022082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 3 q11EdgeS000G022082F02LogP3 q11EdgeS000G022082F02LogP4 q11EdgeS000G022082F02LogP3_exact hBridge19
theorem q11EdgeS000G022082F02LogP5_exact : (q11EdgeS000G022082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F02LogP5 := by
  have hBridge1 : q11EdgeS000G022082F02LogP5 = N3.frac (2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201) (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649) := rfl
  have hBridge2 : q11EdgeS000G022082F02LogP4 = N3.frac (30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361) (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081) := rfl
  have hBridge3 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt4 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge8 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge10 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge9.trans hBridge8
  have hInt11 : (189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30476368484681557833506895451316892706672359992243137244092220710321527597495212165659595361 : Int) * (74300340491420146704441 : Int) * (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 : Int) = (2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201 : Int) * 189691629720312587731078112663361005125208463660577689913238742266293059829961370212344074404074081 * 3711180195580265641910329 := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogP4 * (q11EdgeS000G022082F02LogY ^ 2)) = N3.frac (2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201) (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201 : Int) * 703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 = (2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201 : Int) * 703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 := rfl
  have hBridge19 : (q11EdgeS000G022082F02LogP4 * (q11EdgeS000G022082F02LogY ^ 2)) = q11EdgeS000G022082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 4 q11EdgeS000G022082F02LogP4 q11EdgeS000G022082F02LogP5 q11EdgeS000G022082F02LogP4_exact hBridge19
theorem q11EdgeS000G022082F02LogP6_exact : (q11EdgeS000G022082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F02LogP6 := by
  have hBridge1 : q11EdgeS000G022082F02LogP6 = N3.frac (168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641) (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521) := rfl
  have hBridge2 : q11EdgeS000G022082F02LogP5 = N3.frac (2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201) (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649) := rfl
  have hBridge3 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hInt4 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge8 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge10 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge9.trans hBridge8
  have hInt11 : (703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2264404555353826010520039130144262112335590860826451996636380307417515592109274260584377878641262031792953721698201 : Int) * (74300340491420146704441 : Int) * (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 : Int) = (168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641 : Int) * 703979819485369000081450703746049278698287143659621259924119103788850960755115750811730453807459201350690503531137275082649 * 3711180195580265641910329 := rfl
  have hBridge15 : (q11EdgeS000G022082F02LogP5 * (q11EdgeS000G022082F02LogY ^ 2)) = N3.frac (168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641) (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641 : Int) * 2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 = (168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641 : Int) * 2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 := rfl
  have hBridge19 : (q11EdgeS000G022082F02LogP5 * (q11EdgeS000G022082F02LogY ^ 2)) = q11EdgeS000G022082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02LogY ^ 2) 5 q11EdgeS000G022082F02LogP5 q11EdgeS000G022082F02LogP6 q11EdgeS000G022082F02LogP5_exact hBridge19
def q11EdgeS000G022082F02LogPositive : QI := ⟨((3497365574437 : Rat) / 1099511627776), ((218585348405 : Rat) / 68719476736)⟩
theorem q11EdgeS000G022082F02LogPositive_exact : logPos q11EdgeS000G022082F02LogArgument q11EdgeS000G022082F02LogK = q11EdgeS000G022082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082F02LogArgument q11EdgeS000G022082F02LogK q11EdgeS000G022082F02LogDown q11EdgeS000G022082F02LogUp q11EdgeS000G022082F02LogY q11EdgeS000G022082F02LogH0 q11EdgeS000G022082F02LogP6 q11EdgeS000G022082F02LogPositive
    q11EdgeS000G022082F02LogDown_exact q11EdgeS000G022082F02LogUp_exact q11EdgeS000G022082F02LogY_exact q11EdgeS000G022082F02LogH0_exact q11EdgeS000G022082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F02LogDown = N3.frac (826930739797) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082F02LogUp = N3.frac (413465369899) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G022082F02LogY = N3.frac (-272580887979) (1926442367573) := rfl
  have hBridge7 : q11EdgeS000G022082F02LogH0 = N3.frac (272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428) (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865) := rfl
  have hBridge8 : q11EdgeS000G022082F02LogP6 = N3.frac (168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641) (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826930739797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826930739796 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926442367573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926442367572 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272580887979 : Int) * 1 < (0 : Int) * 1926442367573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272580887978 rfl
  have hBridge16 : q11EdgeS000G022082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082F02LogY) = N3.frac (272580887979) (1926442367573) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272580887979) (1926442367573))
  have hInt18 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272580887979 : Int) * (272863023160733259183439667303479011632533354325478273334186444045858113916924325756822517943952964102782365786997398751888428 : Int) * (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 : Int) = (-74377245149787115032980740965154641466785212167374308329304217935564402088517370551340543158665360308545528290802140123952894007374407012 : Int) * 1926442367573 * 271032230501867065031358520942228972298840550308954185070785854958707619890719564062516224715871792520015843859487850906819865 := rfl
  have hBridge22 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0) = N3.frac (-74377245149787115032980740965154641466785212167374308329304217935564402088517370551340543158665360308545528290802140123952894007374407012) (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74377245149787115032980740965154641466785212167374308329304217935564402088517370551340543158665360308545528290802140123952894007374407012 : Int) * (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 : Int) = (-148754490299574230065961481930309282933570424334748616658608435871128804177034741102681086317330720617091056581604280247905788014748814024 : Int) * 1 * 522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) = N3.frac (-148754490299574230065961481930309282933570424334748616658608435871128804177034741102681086317330720617091056581604280247905788014748814024) (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5033015554712431598382130829478130243709846839913464132591253123874347681648255734473628418179682536722159594872129426216915334559367099262891990199608681018533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272580887979 : Int) * (168246029473112111672664153309382637933605768244476672843158595650914120994189170083785981382990798832686277622320938314773416024148410641 : Int) * (5033015554712431598382130829478130243709846839913464132591253123874347681648255734473628418179682536722159594872129426216915334559367099262891990199608681018533 : Int) = (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539 : Int) * 1926442367573 * 2612595964162271827214828416657238913893367951584592769877180274209949092406954370374083225275813739741697822616531239243474826710378314451721781521 := rfl
  have hBridge32 : ((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) = N3.frac (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539) (5033015554712431598382130829478130243709846839913464132591253123874347681648255734473628418179682536722159594872129426216915334559367099262891990199608681018533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926442367573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272580887979 : Int) * (-272580887979 : Int) * (3711180195580265641910329 : Int) = (74300340491420146704441 : Int) * 1926442367573 * 1926442367573 := rfl
  have hBridge37 : (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) = N3.frac (74300340491420146704441) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082F02LogY ^ 2) = (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogY) := pow_two q11EdgeS000G022082F02LogY
  have hBridge39 : (q11EdgeS000G022082F02LogY ^ 2) = N3.frac (74300340491420146704441) (3711180195580265641910329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711180195580265641910329 - (74300340491420146704441 : Int) * 1) * (3711180195580265641910329 : Int) = (3636879855088845495205888 : Int) * 1 * 3711180195580265641910329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2)) = N3.frac (3636879855088845495205888) (3711180195580265641910329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5033015554712431598382130829478130243709846839913464132591253123874347681648255734473628418179682536722159594872129426216915334559367099262891990199608681018533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711180195580265641910329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4932251175268097609385649352429954781459647300796249114141323253457895674171447010931372212730794511036858799559428925430164637584265091179352031006875531083776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3636879855088845495205888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539 : Int) * 3711180195580265641910329 * (4932251175268097609385649352429954781459647300796249114141323253457895674171447010931372212730794511036858799559428925430164637584265091179352031006875531083776 : Int) = (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539 : Int) * 5033015554712431598382130829478130243709846839913464132591253123874347681648255734473628418179682536722159594872129426216915334559367099262891990199608681018533 * (3636879855088845495205888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))) = N3.frac (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539) (4932251175268097609385649352429954781459647300796249114141323253457895674171447010931372212730794511036858799559428925430164637584265091179352031006875531083776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4932251175268097609385649352429954781459647300796249114141323253457895674171447010931372212730794511036858799559428925430164637584265091179352031006875531083776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539 : Int) * (2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 : Int) = (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539 : Int) * 1 * 4932251175268097609385649352429954781459647300796249114141323253457895674171447010931372212730794511036858799559428925430164637584265091179352031006875531083776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2)))) = N3.frac (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539) (2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G022082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G022082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G022082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((413465369899 : Int) * 1099511627776 - (826930739797 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G022082F02LogUp - q11EdgeS000G022082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826930739797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826930739797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826930739797 : Int) = (1 : Int) * 1099511627776 * (826930739797 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082F02LogUp - q11EdgeS000G022082F02LogDown) / q11EdgeS000G022082F02LogDown) = N3.frac (1) (826930739797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148754490299574230065961481930309282933570424334748616658608435871128804177034741102681086317330720617091056581604280247905788014748814024 : Int) * 2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 - (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539 : Int) * 522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645) * (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) = (-270501104579921650442795818436447180574264849131609995595466517019509643022321955768403045036450281635734229273519329250554962889833516853429210712427958195934171 : Int) * 522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 * 2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) = N3.frac (-270501104579921650442795818436447180574264849131609995595466517019509643022321955768403045036450281635734229273519329250554962889833516853429210712427958195934171) (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-270501104579921650442795818436447180574264849131609995595466517019509643022321955768403045036450281635734229273519329250554962889833516853429210712427958195934171 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880) * (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 : Int) = (57603278952073877672417747148056612036028535653805063834925877837192914064130974594329128157612292838150707607399537089914519044436838614598753323704424477120323760587434490321 : Int) * 949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) + ((q11EdgeS000G022082F02LogK : Rat) * L2.lo)) = N3.frac (57603278952073877672417747148056612036028535653805063834925877837192914064130974594329128157612292838150707607399537089914519044436838614598753323704424477120323760587434490321) (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148754490299574230065961481930309282933570424334748616658608435871128804177034741102681086317330720617091056581604280247905788014748814024 : Int) * 2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 + (45860652112721904904354605889713710960227709953395931445739644597652778603666330280543444635567594432600182204220358156765421554045561479805312584539 : Int) * 522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645) * (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) = (-270501104544608948315999951660094134039185291692234658931351649806290116682129316243579970720431829266347181560417188953305287109124142256814128372977867505839141 : Int) * 522127971816607854755923066572535084151253022219999916909351513022331689414553544523184202125369755212986754236143269440163695742828237645 * 2466125587634048804692824676214977390729823650398124557070661626728947837085723505465686106365397255518429399779714462715082318792132545589676015503437765541888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) = N3.frac (-270501104544608948315999951660094134039185291692234658931351649806290116682129316243579970720431829266347181560417188953305287109124142256814128372977867505839141) (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826930739797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-270501104544608948315999951660094134039185291692234658931351649806290116682129316243579970720431829266347181560417188953305287109124142256814128372977867505839141 : Int) * 826930739797 + (1 : Int) * 949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880) * (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) = (-270501104543460776763601031751827429330976104365134632231649346594642945023889811489045603048025835762648075363656969497855469609775140374137934218875804884184101 : Int) * 949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 * 826930739797 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) + ((q11EdgeS000G022082F02LogUp - q11EdgeS000G022082F02LogDown) / q11EdgeS000G022082F02LogDown)) = N3.frac (-270501104543460776763601031751827429330976104365134632231649346594642945023889811489045603048025835762648075363656969497855469609775140374137934218875804884184101) (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-270501104543460776763601031751827429330976104365134632231649346594642945023889811489045603048025835762648075363656969497855469609775140374137934218875804884184101 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880) * (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 : Int) = (57603278952769313648139908983551898885857683608139116776076010606813486874700607466163132875912434432486408589772121422753959769279564879934176029492598314057468923739063322159 : Int) * 949458351239108789806737500342766295430982105403277954472204726290644917278003549604289150950677943374595318915190068145306692734971030052025265968823539733626880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) + ((q11EdgeS000G022082F02LogUp - q11EdgeS000G022082F02LogDown) / q11EdgeS000G022082F02LogDown)) + ((q11EdgeS000G022082F02LogK : Rat) * L2.hi)) = N3.frac (57603278952769313648139908983551898885857683608139116776076010606813486874700607466163132875912434432486408589772121422753959769279564879934176029492598314057468923739063322159) (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497365574437 : Int) * 18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 ≤ (57603278952073877672417747148056612036028535653805063834925877837192914064130974594329128157612292838150707607399537089914519044436838614598753323704424477120323760587434490321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5228173159448805186082560444752896075839743508648273488521026518813416479955003653789975466792456093627631318741323958946768598821152261487865452082660724419810424607626756096 rfl
  have hInt115 : (57603278952073877672417747148056612036028535653805063834925877837192914064130974594329128157612292838150707607399537089914519044436838614598753323704424477120323760587434490321 : Int) * 1099511627776 < ((3497365574437 : Int)+1) * 18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12881307722034440469105761629045594361305148333302676265663786528417207094836018639382653907724564005527705422042178012208525680944377944277386965840761893180189575392373243903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) + ((q11EdgeS000G022082F02LogK : Rat) * L2.lo))) = N3.frac (3497365574437) 1099511627776 := root129_rdn_cert (3497365574437 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497365574480 : Int)-1) * 18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 < (57603278952769313648139908983551898885857683608139116776076010606813486874700607466163132875912434432486408589772121422753959769279564879934176029492598314057468923739063322159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9269917817417464531299812776910032476729349538051198936794091382071563043656177627592561856408060447585970521962684595715686441208785493532616400514983320472321624580380688383 rfl
  have hInt119 : (57603278952769313648139908983551898885857683608139116776076010606813486874700607466163132875912434432486408589772121422753959769279564879934176029492598314057468923739063322159 : Int) * 1099511627776 ≤ (3497365574480 : Int) * 18109480881483245655188322073798490437144891841950949754184813047230623574791022293172629374517020099155336740783501971155294279765530205765252417923422617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8839563064065781123888509296888457960415542303899750817390721665159060531134844665580067518108959651569366218820817375439607838556744712232636017408439297127678375419619311616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) + ((q11EdgeS000G022082F02LogUp - q11EdgeS000G022082F02LogDown) / q11EdgeS000G022082F02LogDown)) + ((q11EdgeS000G022082F02LogK : Rat) * L2.hi))) = N3.frac (3497365574480) 1099511627776 := root129_rup_cert (3497365574480 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082F02LogPositive.lo = N3.frac (3497365574437) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G022082F02LogPositive.hi = N3.frac (218585348405) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497365574437 : Int) * 1099511627776 = (3497365574437 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) + ((q11EdgeS000G022082F02LogK : Rat) * L2.lo))) = q11EdgeS000G022082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497365574480 : Int) * 68719476736 = (218585348405 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082F02LogY * q11EdgeS000G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F02LogY) * q11EdgeS000G022082F02LogP6) / ((1 : Rat) - (q11EdgeS000G022082F02LogY ^ 2))))) + ((q11EdgeS000G022082F02LogUp - q11EdgeS000G022082F02LogDown) / q11EdgeS000G022082F02LogDown)) + ((q11EdgeS000G022082F02LogK : Rat) * L2.hi))) = q11EdgeS000G022082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082F02LogValue : QI := ⟨((3497365574437 : Rat) / 1099511627776), ((218585348405 : Rat) / 68719476736)⟩
theorem q11EdgeS000G022082F02LogValue_exact : logI q11EdgeS000G022082F02LogArgument = q11EdgeS000G022082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082F02LogArgument q11EdgeS000G022082F02LogK q11EdgeS000G022082F02LogPositive q11EdgeS000G022082F02LogValue q11EdgeS000G022082F02LogK_exact q11EdgeS000G022082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F02LogArgument = N3.frac (602029797892396797481756012138434162783187081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (602029797892396797481756012138434162783187081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602029797892396797481756012138434162783187080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F02LogPositive.lo = N3.frac (3497365574437) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G022082F02LogPositive.hi = N3.frac (218585348405) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G022082F02LogValue.lo = N3.frac (3497365574437) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G022082F02LogValue.hi = N3.frac (218585348405) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497365574437 : Int) * 1099511627776 = (3497365574437 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G022082F02LogPositive.lo = q11EdgeS000G022082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (218585348405 : Int) * 68719476736 = (218585348405 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G022082F02LogPositive.hi = q11EdgeS000G022082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082F02AtanMagnitude : Rat := ((24535499709612013159741 : Rat) / 197615515650000000000)
def q11EdgeS000G022082F02AtanReduced : Rat := ((197615515650000000000 : Rat) / 24535499709612013159741)
def q11EdgeS000G022082F02AtanRatio : Rat := ((197615515650000000000 : Rat) / 24535499709612013159741)
def q11EdgeS000G022082F02AtanDown : Rat := ((2213940615 : Rat) / 274877906944)
def q11EdgeS000G022082F02AtanUp : Rat := ((8855762461 : Rat) / 1099511627776)
def q11EdgeS000G022082F02AtanIndex : Nat := 0
theorem q11EdgeS000G022082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082F02AtanArgument = q11EdgeS000G022082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082F02AtanArgument = N3.frac (24535499709612013159741) (197615515650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (0 : Int) * 197615515650000000000 ≤ (24535499709612013159741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24535499709612013159741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082F02AtanMagnitude = N3.frac (24535499709612013159741) (197615515650000000000) := rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24535499709612013159741 : Int) * 197615515650000000000 = (24535499709612013159741 : Int) * 197615515650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082F02AtanArgument = q11EdgeS000G022082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082F02AtanMagnitude = q11EdgeS000G022082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G022082F02AtanMagnitude = N3.frac (24535499709612013159741) (197615515650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (1 : Int) * 197615515650000000000 < (24535499709612013159741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24337884193962013159740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197615515650000000000 * (24535499709612013159741 : Int) = (197615515650000000000 : Int) * 1 * (24535499709612013159741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082F02AtanMagnitude) = N3.frac (197615515650000000000) (24535499709612013159741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082F02AtanReduced = N3.frac (197615515650000000000) (24535499709612013159741) := rfl
  have hInt14 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197615515650000000000 : Int) * 24535499709612013159741 = (197615515650000000000 : Int) * 24535499709612013159741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082F02AtanMagnitude) = q11EdgeS000G022082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082F02AtanIndex_exact : atIdx q11EdgeS000G022082F02AtanReduced = q11EdgeS000G022082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G022082F02AtanReduced = N3.frac (197615515650000000000) (24535499709612013159741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24535499709612013159741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24535499709612013159740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197615515650000000000 : Int) * 8 < (1 : Int) * 24535499709612013159741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22954575584412013159740 rfl
  have hBridge13 : q11EdgeS000G022082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082F02AtanIndex]
theorem q11EdgeS000G022082F02AtanRatio_exact : (q11EdgeS000G022082F02AtanReduced - (q11EdgeS000G022082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082F02AtanReduced * ((q11EdgeS000G022082F02AtanIndex : Rat) / 4)) = q11EdgeS000G022082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G022082F02AtanReduced = N3.frac (197615515650000000000) (24535499709612013159741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197615515650000000000 : Int) * 1 - (0 : Int) * 24535499709612013159741) * (24535499709612013159741 : Int) = (197615515650000000000 : Int) * 24535499709612013159741 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082F02AtanReduced - ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (197615515650000000000) (24535499709612013159741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197615515650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24535499709612013159741 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082F02AtanReduced * ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082F02AtanReduced * ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197615515650000000000 : Int) * 1 * (24535499709612013159741 : Int) = (197615515650000000000 : Int) * 24535499709612013159741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F02AtanReduced - ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F02AtanReduced * ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197615515650000000000) (24535499709612013159741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082F02AtanRatio = N3.frac (197615515650000000000) (24535499709612013159741) := rfl
  have hInt35 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24535499709612013159741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197615515650000000000 : Int) * 24535499709612013159741 = (197615515650000000000 : Int) * 24535499709612013159741 := rfl
  have hBridge38 : ((q11EdgeS000G022082F02AtanReduced - ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F02AtanReduced * ((q11EdgeS000G022082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082F02AtanDown_exact : rdn q11EdgeS000G022082F02AtanRatio = q11EdgeS000G022082F02AtanDown := by
  have hBridge1 : q11EdgeS000G022082F02AtanRatio = N3.frac (197615515650000000000) (24535499709612013159741) := rfl
  have hInt2 : 0 < (24535499709612013159741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8855762460 : Int) * 24535499709612013159741 ≤ (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20402135389339668877140 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 < ((8855762460 : Int)+1) * 24535499709612013159741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4133364320272344282600 rfl
  have hBridge5 : (rdn q11EdgeS000G022082F02AtanRatio) = N3.frac (8855762460) 1099511627776 := root129_rdn_cert (8855762460 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8855762460 : Int) * 274877906944 = (2213940615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082F02AtanRatio) = q11EdgeS000G022082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082F02AtanUp_exact : rup q11EdgeS000G022082F02AtanRatio = q11EdgeS000G022082F02AtanUp := by
  have hBridge1 : q11EdgeS000G022082F02AtanRatio = N3.frac (197615515650000000000) (24535499709612013159741) := rfl
  have hInt2 : 0 < (24535499709612013159741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8855762461 : Int)-1) * 24535499709612013159741 < (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20402135389339668877139 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 ≤ (8855762461 : Int) * 24535499709612013159741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4133364320272344282601 rfl
  have hBridge5 : (rup q11EdgeS000G022082F02AtanRatio) = N3.frac (8855762461) 1099511627776 := root129_rup_cert (8855762461 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F02AtanUp = N3.frac (8855762461) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8855762461 : Int) * 1099511627776 = (8855762461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082F02AtanRatio) = q11EdgeS000G022082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082F02AtanH0 : Rat := ((189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777 : Rat) / (77 * 2 ^ 380))
def q11EdgeS000G022082F02AtanH1 : Rat := ((2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637 : Rat) / (231 * 2 ^ 304))
def q11EdgeS000G022082F02AtanH2 : Rat := ((33213115317198124351162180294421499276207397305959041736275191331784237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G022082F02AtanH3 : Rat := ((62795730102661690551995989670480394948992645031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G022082F02AtanH4 : Rat := ((831092387187636838406471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G022082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F02AtanP1 : Rat := ((4901533046746578225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G022082F02AtanP2 : Rat := ((24025026208348793799080425746044150625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G022082F02AtanP3 : Rat := ((117759459909174255322640113861393078949164996495245140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G022082F02AtanP4 : Rat := ((577201884311846419592311886811294298585455925337070706959905931777687890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G022082F02AtanP5 : Rat := ((2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G022082F02AtanP6 : Rat := ((13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G022082F02AtanH6_exact : hsum (-q11EdgeS000G022082F02AtanDown ^ 2) 6 0 = q11EdgeS000G022082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge8 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (-4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082F02AtanH5_exact : hsum (-q11EdgeS000G022082F02AtanDown ^ 2) 5 1 = q11EdgeS000G022082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge8 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (-4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4901533046746578225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH6)) = q11EdgeS000G022082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F02AtanDown ^ 2) 5 0 q11EdgeS000G022082F02AtanH6 q11EdgeS000G022082F02AtanH5 q11EdgeS000G022082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_271a038034f53754 : q11EdgeS000G022082F02AtanH4 = N3.frac (831092387187636838406471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanH4_exact : hsum (-q11EdgeS000G022082F02AtanDown ^ 2) 4 2 = q11EdgeS000G022082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge8 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (-4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F02AtanH4 = N3.frac (831092387187636838406471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_271a038034f53754
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4901533046746578225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-4901533046746578225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH5) = N3.frac (-4901533046746578225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-4901533046746578225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831092387187636838406471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH5)) = N3.frac (831092387187636838406471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831092387187636838406471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831092387187636838406471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH5)) = q11EdgeS000G022082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F02AtanDown ^ 2) 4 1 q11EdgeS000G022082F02AtanH5 q11EdgeS000G022082F02AtanH4 q11EdgeS000G022082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1011cc67ea75c9be : q11EdgeS000G022082F02AtanH3 = N3.frac (62795730102661690551995989670480394948992645031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanH3_exact : hsum (-q11EdgeS000G022082F02AtanDown ^ 2) 3 3 = q11EdgeS000G022082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge8 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (-4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F02AtanH3 = N3.frac (62795730102661690551995989670480394948992645031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1011cc67ea75c9be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F02AtanH4 = N3.frac (831092387187636838406471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_271a038034f53754
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4901533046746578225 : Int) * (831092387187636838406471 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-452625200077744938370426471055864549743775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH4) = N3.frac (-452625200077744938370426471055864549743775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-452625200077744938370426471055864549743775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62795730102661690551995989670480394948992645031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH4)) = N3.frac (62795730102661690551995989670480394948992645031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62795730102661690551995989670480394948992645031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62795730102661690551995989670480394948992645031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH4)) = q11EdgeS000G022082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F02AtanDown ^ 2) 3 2 q11EdgeS000G022082F02AtanH4 q11EdgeS000G022082F02AtanH3 q11EdgeS000G022082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e711fa3c095c14e8 : q11EdgeS000G022082F02AtanH2 = N3.frac (33213115317198124351162180294421499276207397305959041736275191331784237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanH2_exact : hsum (-q11EdgeS000G022082F02AtanDown ^ 2) 2 4 = q11EdgeS000G022082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge8 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (-4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F02AtanH2 = N3.frac (33213115317198124351162180294421499276207397305959041736275191331784237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e711fa3c095c14e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F02AtanH3 = N3.frac (62795730102661690551995989670480394948992645031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1011cc67ea75c9be
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4901533046746578225 : Int) * (62795730102661690551995989670480394948992645031 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-307795346292775173516458557337142742712924522188712088891299049975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH3) = N3.frac (-307795346292775173516458557337142742712924522188712088891299049975) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-307795346292775173516458557337142742712924522188712088891299049975 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33213115317198124351162180294421499276207397305959041736275191331784237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH3)) = N3.frac (33213115317198124351162180294421499276207397305959041736275191331784237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33213115317198124351162180294421499276207397305959041736275191331784237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33213115317198124351162180294421499276207397305959041736275191331784237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH3)) = q11EdgeS000G022082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F02AtanDown ^ 2) 2 3 q11EdgeS000G022082F02AtanH3 q11EdgeS000G022082F02AtanH2 q11EdgeS000G022082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e3d3725b24316f6 : q11EdgeS000G022082F02AtanH1 = N3.frac (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanH1_exact : hsum (-q11EdgeS000G022082F02AtanDown ^ 2) 1 5 = q11EdgeS000G022082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge8 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (-4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F02AtanH1 = N3.frac (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0e3d3725b24316f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F02AtanH2 = N3.frac (33213115317198124351162180294421499276207397305959041736275191331784237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e711fa3c095c14e8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4901533046746578225 : Int) * (33213115317198124351162180294421499276207397305959041736275191331784237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-32559036462530313463334564573987385081306963955255863841079750112976487650682952748487865 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH2) = N3.frac (-32559036462530313463334564573987385081306963955255863841079750112976487650682952748487865) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-32559036462530313463334564573987385081306963955255863841079750112976487650682952748487865 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH2)) = N3.frac (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH2)) = q11EdgeS000G022082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F02AtanDown ^ 2) 1 4 q11EdgeS000G022082F02AtanH2 q11EdgeS000G022082F02AtanH1 q11EdgeS000G022082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43399e697d5039f5 : q11EdgeS000G022082F02AtanH0 = N3.frac (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanH0_exact : hsum (-q11EdgeS000G022082F02AtanDown ^ 2) 0 6 = q11EdgeS000G022082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge8 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (-4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F02AtanH0 = N3.frac (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_43399e697d5039f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F02AtanH1 = N3.frac (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0e3d3725b24316f6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4901533046746578225 : Int) * (2509530645734699267342335084426631932260165140104567693192201794354258831845478773159700103637 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-4100182463963969447608719870347859124379497638118290924077236929101224831532929650734526303389042277735875834775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH1) = N3.frac (-4100182463963969447608719870347859124379497638118290924077236929101224831532929650734526303389042277735875834775) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-4100182463963969447608719870347859124379497638118290924077236929101224831532929650734526303389042277735875834775 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH1)) = N3.frac (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F02AtanDown ^ 2)) * q11EdgeS000G022082F02AtanH1)) = q11EdgeS000G022082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F02AtanDown ^ 2) 0 5 q11EdgeS000G022082F02AtanH1 q11EdgeS000G022082F02AtanH0 q11EdgeS000G022082F02AtanH1_exact hBridge33
theorem q11EdgeS000G022082F02AtanP0_exact : (q11EdgeS000G022082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_66cacddc22f04f0a : q11EdgeS000G022082F02AtanP1 = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanP1_exact : (q11EdgeS000G022082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G022082F02AtanP1 = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_66cacddc22f04f0a
  have hBridge2 : q11EdgeS000G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge10 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4901533046746578225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02AtanP0 * (q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4901533046746578225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (4901533046746578225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F02AtanP0 * (q11EdgeS000G022082F02AtanDown ^ 2)) = q11EdgeS000G022082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02AtanDown ^ 2) 0 q11EdgeS000G022082F02AtanP0 q11EdgeS000G022082F02AtanP1 q11EdgeS000G022082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c5313bfd1011aab4 : q11EdgeS000G022082F02AtanP2 = N3.frac (24025026208348793799080425746044150625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanP2_exact : (q11EdgeS000G022082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G022082F02AtanP2 = N3.frac (24025026208348793799080425746044150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c5313bfd1011aab4
  have hBridge2 : q11EdgeS000G022082F02AtanP1 = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_66cacddc22f04f0a
  have hBridge3 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge10 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4901533046746578225 : Int) * (4901533046746578225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (24025026208348793799080425746044150625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02AtanP1 * (q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (24025026208348793799080425746044150625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24025026208348793799080425746044150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (24025026208348793799080425746044150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F02AtanP1 * (q11EdgeS000G022082F02AtanDown ^ 2)) = q11EdgeS000G022082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02AtanDown ^ 2) 1 q11EdgeS000G022082F02AtanP1 q11EdgeS000G022082F02AtanP2 q11EdgeS000G022082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c93dd78fdc07c8c1 : q11EdgeS000G022082F02AtanP3 = N3.frac (117759459909174255322640113861393078949164996495245140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanP3_exact : (q11EdgeS000G022082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G022082F02AtanP3 = N3.frac (117759459909174255322640113861393078949164996495245140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c93dd78fdc07c8c1
  have hBridge2 : q11EdgeS000G022082F02AtanP2 = N3.frac (24025026208348793799080425746044150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c5313bfd1011aab4
  have hBridge3 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge10 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24025026208348793799080425746044150625 : Int) * (4901533046746578225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (117759459909174255322640113861393078949164996495245140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02AtanP2 * (q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (117759459909174255322640113861393078949164996495245140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117759459909174255322640113861393078949164996495245140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (117759459909174255322640113861393078949164996495245140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F02AtanP2 * (q11EdgeS000G022082F02AtanDown ^ 2)) = q11EdgeS000G022082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02AtanDown ^ 2) 2 q11EdgeS000G022082F02AtanP2 q11EdgeS000G022082F02AtanP3 q11EdgeS000G022082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2631629eac90e7aa : q11EdgeS000G022082F02AtanP4 = N3.frac (577201884311846419592311886811294298585455925337070706959905931777687890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanP4_exact : (q11EdgeS000G022082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G022082F02AtanP4 = N3.frac (577201884311846419592311886811294298585455925337070706959905931777687890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2631629eac90e7aa
  have hBridge2 : q11EdgeS000G022082F02AtanP3 = N3.frac (117759459909174255322640113861393078949164996495245140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c93dd78fdc07c8c1
  have hBridge3 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge10 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117759459909174255322640113861393078949164996495245140625 : Int) * (4901533046746578225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (577201884311846419592311886811294298585455925337070706959905931777687890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02AtanP3 * (q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (577201884311846419592311886811294298585455925337070706959905931777687890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577201884311846419592311886811294298585455925337070706959905931777687890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (577201884311846419592311886811294298585455925337070706959905931777687890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F02AtanP3 * (q11EdgeS000G022082F02AtanDown ^ 2)) = q11EdgeS000G022082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02AtanDown ^ 2) 3 q11EdgeS000G022082F02AtanP3 q11EdgeS000G022082F02AtanP4 q11EdgeS000G022082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a9130486fd9e583 : q11EdgeS000G022082F02AtanP5 = N3.frac (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanP5_exact : (q11EdgeS000G022082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G022082F02AtanP5 = N3.frac (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a9130486fd9e583
  have hBridge2 : q11EdgeS000G022082F02AtanP4 = N3.frac (577201884311846419592311886811294298585455925337070706959905931777687890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2631629eac90e7aa
  have hBridge3 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge10 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577201884311846419592311886811294298585455925337070706959905931777687890625 : Int) * (4901533046746578225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02AtanP4 * (q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F02AtanP4 * (q11EdgeS000G022082F02AtanDown ^ 2)) = q11EdgeS000G022082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02AtanDown ^ 2) 4 q11EdgeS000G022082F02AtanP4 q11EdgeS000G022082F02AtanP5 q11EdgeS000G022082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_902d1c5dfa80c110 : q11EdgeS000G022082F02AtanP6 = N3.frac (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanP6_exact : (q11EdgeS000G022082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G022082F02AtanP6 = N3.frac (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_902d1c5dfa80c110
  have hBridge2 : q11EdgeS000G022082F02AtanP5 = N3.frac (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a9130486fd9e583
  have hBridge3 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2213940615 : Int) * (2213940615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4901533046746578225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F02AtanDown ^ 2) = (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanDown) := pow_two q11EdgeS000G022082F02AtanDown
  have hBridge10 : (q11EdgeS000G022082F02AtanDown ^ 2) = N3.frac (4901533046746578225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2829174110598910553164692207156004002649980280406710454556443896761380438086028413736806640625 : Int) * (4901533046746578225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F02AtanP5 * (q11EdgeS000G022082F02AtanDown ^ 2)) = N3.frac (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F02AtanP5 * (q11EdgeS000G022082F02AtanDown ^ 2)) = q11EdgeS000G022082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F02AtanDown ^ 2) 5 q11EdgeS000G022082F02AtanP5 q11EdgeS000G022082F02AtanP6 q11EdgeS000G022082F02AtanP5_exact hBridge19
def q11EdgeS000G022082F02AtanSeries : QI := ⟨((412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Rat) / (1001 * 2 ^ 494)), ((412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G022082F02AtanShifted : QI := ⟨((412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Rat) / (1001 * 2 ^ 494)), ((412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G022082F02AtanPositive : QI := ⟨((7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G022082F02AtanValue : QI := ⟨((1718253255205 : Rat) / 1099511627776), ((1718253255207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2042b8e407690e89 : q11EdgeS000G022082F02AtanSeries.lo = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c83cb3b5586f12b : q11EdgeS000G022082F02AtanSeries.hi = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanSeries_exact : atser q11EdgeS000G022082F02AtanRatio = q11EdgeS000G022082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082F02AtanRatio q11EdgeS000G022082F02AtanDown q11EdgeS000G022082F02AtanUp q11EdgeS000G022082F02AtanH0 q11EdgeS000G022082F02AtanP6 q11EdgeS000G022082F02AtanSeries
    q11EdgeS000G022082F02AtanDown_exact q11EdgeS000G022082F02AtanUp_exact q11EdgeS000G022082F02AtanH0_exact q11EdgeS000G022082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F02AtanDown = N3.frac (2213940615) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G022082F02AtanUp = N3.frac (8855762461) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082F02AtanH0 = N3.frac (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_43399e697d5039f5
  have hBridge7 : q11EdgeS000G022082F02AtanP6 = N3.frac (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_902d1c5dfa80c110
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2213940615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2213940615 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (2213940615 : Int) * (189618054637684467239645271762070793577821865741476843798577084771003434800498793137780421825330267479104161327516777 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (419803112499658751576487605346761146407220991800132674567680687182822478609328700386215366830931114960802366578501709694197855 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanH0) = N3.frac (419803112499658751576487605346761146407220991800132674567680687182822478609328700386215366830931114960802366578501709694197855) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2213940615 : Int) * (13867290398100418713641767061509295336987011682053155187193135201472611640612819916841907585962874312676025390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (30701357432354035838637562657844632146585656890376946857824809871726422721274505503577221738639811322973661949075927734375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanP6) = N3.frac (30701357432354035838637562657844632146585656890376946857824809871726422721274505503577221738639811322973661949075927734375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30701357432354035838637562657844632146585656890376946857824809871726422721274505503577221738639811322973661949075927734375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (30701357432354035838637562657844632146585656890376946857824809871726422721274505503577221738639811322973661949075927734375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanP6) / (13 : Rat)) = N3.frac (30701357432354035838637562657844632146585656890376946857824809871726422721274505503577221738639811322973661949075927734375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((419803112499658751576487605346761146407220991800132674567680687182822478609328700386215366830931114960802366578501709694197855 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (30701357432354035838637562657844632146585656890376946857824809871726422721274505503577221738639811322973661949075927734375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanH0) - ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanP6) / (13 : Rat))) = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((419803112499658751576487605346761146407220991800132674567680687182822478609328700386215366830931114960802366578501709694197855 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (30701357432354035838637562657844632146585656890376946857824809871726422721274505503577221738639811322973661949075927734375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (412352542757530646411458531592122915114061544683936698391290808001397300109324058902376557660992124279063283357547964451627950016052067030784638539515 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanH0) + ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanP6) / (13 : Rat))) = N3.frac (412352542757530646411458531592122915114061544683936698391290808001397300109324058902376557660992124279063283357547964451627950016052067030784638539515) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8855762461 : Int) * 274877906944 - (2213940615 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G022082F02AtanUp - q11EdgeS000G022082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((412352542757530646411458531592122915114061544683936698391290808001397300109324058902376557660992124279063283357547964451627950016052067030784638539515 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanH0) + ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F02AtanUp - q11EdgeS000G022082F02AtanDown)) = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082F02AtanSeries.lo = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2042b8e407690e89
  have hBridge52 : q11EdgeS000G022082F02AtanSeries.hi = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c83cb3b5586f12b
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanH0) - ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanP6) / (13 : Rat))) = q11EdgeS000G022082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanH0) + ((q11EdgeS000G022082F02AtanDown * q11EdgeS000G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F02AtanUp - q11EdgeS000G022082F02AtanDown)) = q11EdgeS000G022082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ed7cbb81d50360d5 : q11EdgeS000G022082F02AtanShifted.lo = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d6e5506d47f0976 : q11EdgeS000G022082F02AtanShifted.hi = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanShifted_exact : atanS q11EdgeS000G022082F02AtanReduced = q11EdgeS000G022082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082F02AtanReduced q11EdgeS000G022082F02AtanRatio q11EdgeS000G022082F02AtanIndex q11EdgeS000G022082F02AtanSeries q11EdgeS000G022082F02AtanShifted
    q11EdgeS000G022082F02AtanIndex_exact q11EdgeS000G022082F02AtanRatio_exact q11EdgeS000G022082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F02AtanSeries.lo = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2042b8e407690e89
  have hBridge5 : q11EdgeS000G022082F02AtanSeries.hi = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c83cb3b5586f12b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082F02AtanSeries.lo) = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082F02AtanSeries.hi) = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082F02AtanShifted.lo = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed7cbb81d50360d5
  have hBridge17 : q11EdgeS000G022082F02AtanShifted.hi = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d6e5506d47f0976
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082F02AtanSeries.lo) = q11EdgeS000G022082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082F02AtanSeries.hi) = q11EdgeS000G022082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7c2e0fb4c4c3903a : q11EdgeS000G022082F02AtanPositive.lo = N3.frac (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7a74e6c69e3e961 : q11EdgeS000G022082F02AtanPositive.hi = N3.frac (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F02AtanPositive_exact : atanP q11EdgeS000G022082F02AtanMagnitude = q11EdgeS000G022082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082F02AtanMagnitude q11EdgeS000G022082F02AtanReduced q11EdgeS000G022082F02AtanShifted q11EdgeS000G022082F02AtanPositive
    q11EdgeS000G022082F02AtanReduced_exact q11EdgeS000G022082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F02AtanMagnitude = N3.frac (24535499709612013159741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (1 : Int) * 197615515650000000000 < (24535499709612013159741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24337884193962013159740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082F02AtanShifted.lo = N3.frac (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed7cbb81d50360d5
  have hBridge24 : q11EdgeS000G022082F02AtanShifted.hi = N3.frac (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d6e5506d47f0976
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (412352542804094842444732291428274795542598667172768378522363152215270688229632534256073282220961227751989832421632654635811786439186027749520207861499 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F02AtanShifted.hi) = N3.frac (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (412352542757530646411458526864113870531540025533752049083217457427206138991274242797355837415123025202789435806655816701097006278108126873091767445765 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F02AtanShifted.lo) = N3.frac (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082F02AtanPositive.lo = N3.frac (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c2e0fb4c4c3903a
  have hBridge46 : q11EdgeS000G022082F02AtanPositive.hi = N3.frac (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7a74e6c69e3e961
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F02AtanShifted.hi) = q11EdgeS000G022082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F02AtanShifted.lo) = q11EdgeS000G022082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082F02AtanValue_exact : atanI q11EdgeS000G022082F02AtanArgument = q11EdgeS000G022082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082F02AtanArgument q11EdgeS000G022082F02AtanMagnitude q11EdgeS000G022082F02AtanPositive q11EdgeS000G022082F02AtanValue
    q11EdgeS000G022082F02AtanMagnitude_exact q11EdgeS000G022082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F02AtanArgument = N3.frac (24535499709612013159741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (0 : Int) * 197615515650000000000 ≤ (24535499709612013159741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24535499709612013159741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F02AtanPositive.lo = N3.frac (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c2e0fb4c4c3903a
  have hBridge10 : q11EdgeS000G022082F02AtanPositive.hi = N3.frac (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7a74e6c69e3e961
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1718253255205 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 771268393991173878103365364007586559640946160413839383740044536662953366891200062268165664011501997777792786943890923582774279927829722856697271085709442032894738432 rfl
  have hInt13 : (7630260602014898464199200513605957334509546358647005182131575789330608048695513765925452723244908954664768031656882130396073202611753185396473259433939467583591712757 : Int) * 1099511627776 < ((1718253255205 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4111341447987432721291914053215787615443970622098092056900605645501104618356589602951250600311240913364374022513184122539637319533057110880172207314290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G022082F02AtanPositive.lo) = N3.frac (1718253255205) 1099511627776 := root129_rdn_cert (1718253255205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1718253255207 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 771268420833605849616125950570993052491451990913761921734323174917543774435992325728650354869146939660361921145408189767949853216340996246214304118469607343075098623 rfl
  have hInt17 : (7630260602019339172005717460345849235019326657561794112012656205036768222145356105606063418902905849248380104415928786191590667762656982265233476497990994952959653899 : Int) * 1099511627776 ≤ (1718253255207 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4111341421145000749779153466652381122593464791598169518906327007246514210811797339490765909453595971481804888311666856354461746244545837490655174281530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G022082F02AtanPositive.hi) = N3.frac (1718253255207) 1099511627776 := root129_rup_cert (1718253255207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082F02AtanValue.lo = N3.frac (1718253255205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082F02AtanValue.hi = N3.frac (1718253255207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718253255205 : Int) * 1099511627776 = (1718253255205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082F02AtanPositive.lo) = q11EdgeS000G022082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718253255207 : Int) * 1099511627776 = (1718253255207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082F02AtanPositive.hi) = q11EdgeS000G022082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082F02 : EV := ⟨⟨((813122407659 : Rat) / 274877906944), ((3252489630743 : Rat) / 1099511627776)⟩, ⟨((3497365574437 : Rat) / 2199023255552), ((218585348405 : Rat) / 137438953472)⟩, ⟨((1718253255205 : Rat) / 1099511627776), ((1718253255207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082F02AtU_exact : edge q11EdgeS000G022082F02U q11EdgeS000G022082Y = q11EdgeS000G022082F02 := by
  refine q11Edge082_exact q11EdgeS000G022082F02U q11EdgeS000G022082Y q11EdgeS000G022082F02LogArgument q11EdgeS000G022082F02AtanArgument q11EdgeS000G022082F02LogValue q11EdgeS000G022082F02AtanValue q11EdgeS000G022082F02
    q11EdgeS000G022082F02LogArgument_exact q11EdgeS000G022082F02AtanArgument_exact q11EdgeS000G022082F02LogValue_exact q11EdgeS000G022082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F02U = N3.frac (24535499709612013159741) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (24535499709612013159741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24535499709612013159741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082F02LogValue.lo = N3.frac (3497365574437) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G022082F02LogValue.hi = N3.frac (218585348405) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497365574437 : Int) * (2199023255552 : Int) = (3497365574437 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.lo) = N3.frac (3497365574437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (218585348405 : Int) * (137438953472 : Int) = (218585348405 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.hi) = N3.frac (218585348405) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082F02AtanValue.lo = N3.frac (1718253255205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082F02AtanValue.hi = N3.frac (1718253255207) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497365574437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298342318885 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298342318885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199678285156604290181489491968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24535499709612013159741 : Int) * (1298342318885 : Int) * (2199678285156604290181489491968000 : Int) = (6371095517595981057894253173201757 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.lo) - (1 : Rat))) = N3.frac (6371095517595981057894253173201757) (2199678285156604290181489491968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1718253255205 : Int) * (8592493301392985508521443328 : Int) = (530552348507229877278515625 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.lo) = N3.frac (530552348507229877278515625) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199678285156604290181489491968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199678285156604290181489491968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6371095517595981057894253173201757 : Int) * 8592493301392985508521443328 + (530552348507229877278515625 : Int) * 2199678285156604290181489491968000) * (2199678285156604290181489491968000 : Int) = (6506916918813831906477553173201757 : Int) * 2199678285156604290181489491968000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.lo)) = N3.frac (6506916918813831906477553173201757) (2199678285156604290181489491968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((218585348405 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81146394933 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.hi) - (1 : Rat)) = N3.frac (81146394933) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24535499709612013159741 : Int) * (81146394933 : Int) * (687399464111438840681715466240000 : Int) = (1990967349314683236061536401992353 : Int) * 5001489364887230045000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.hi) - (1 : Rat))) = N3.frac (1990967349314683236061536401992353) (687399464111438840681715466240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1718253255207 : Int) * (8592493301392985508521443328 : Int) = (530552348507847425764921875 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.hi) = N3.frac (530552348507847425764921875) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687399464111438840681715466240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1990967349314683236061536401992353 : Int) * 8592493301392985508521443328 + (530552348507847425764921875 : Int) * 687399464111438840681715466240000) * (687399464111438840681715466240000 : Int) = (2033411537195311030122730151992353 : Int) * 687399464111438840681715466240000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.hi)) = N3.frac (2033411537195311030122730151992353) (687399464111438840681715466240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199678285156604290181489491968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3252489630636 : Int) * 2199678285156604290181489491968000 ≤ (6506916918813831906477553173201757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1156989406774168737342292001554432 rfl
  have hInt80 : (6506916918813831906477553173201757 : Int) * 1099511627776 < ((3252489630636 : Int)+1) * 2199678285156604290181489491968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042688878382435552839197490413567 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.lo))) = N3.frac (3252489630636) 1099511627776 := root129_rdn_cert (3252489630636 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687399464111438840681715466240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3252489630743 : Int)-1) * 687399464111438840681715466240000 < (2033411537195311030122730151992353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52404297661094132259969384316927 rfl
  have hInt84 : (2033411537195311030122730151992353 : Int) * 1099511627776 ≤ (3252489630743 : Int) * 687399464111438840681715466240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634995166450344708421746081923072 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.hi))) = N3.frac (3252489630743) 1099511627776 := root129_rup_cert (3252489630743 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082F02.g.lo = N3.frac (813122407659) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3252489630636 : Int) * 274877906944 = (813122407659 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.lo))) = q11EdgeS000G022082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082F02.g.hi = N3.frac (3252489630743) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3252489630743 : Int) * 1099511627776 = (3252489630743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F02AtanValue.hi))) = q11EdgeS000G022082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082F02.l.lo = N3.frac (3497365574437) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497365574437 : Int) * 2199023255552 = (3497365574437 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.lo) = q11EdgeS000G022082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082F02.l.hi = N3.frac (218585348405) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (218585348405 : Int) * 137438953472 = (218585348405 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F02LogValue.hi) = q11EdgeS000G022082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082F02.a.lo = N3.frac (1718253255205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718253255205 : Int) * 1099511627776 = (1718253255205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082F02AtanValue.lo = q11EdgeS000G022082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082F02.a.hi = N3.frac (1718253255207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718253255207 : Int) * 1099511627776 = (1718253255207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082F02AtanValue.hi = q11EdgeS000G022082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082F02_exact : edge (q11EdgeS000G022082X + frequencyEdge 2) q11EdgeS000G022082Y = q11EdgeS000G022082F02 := by
  rw [q11EdgeS000G022082F02U_exact]
  exact q11EdgeS000G022082F02AtU_exact

end Li2Lean.P0.Q11Data
end
