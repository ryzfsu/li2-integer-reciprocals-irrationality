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
def q11EdgeS000G022082F04U : Rat := ((34538478439386473249741 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082F04LogArgument : Rat := ((1192945544799989888122931443241363369356567081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082F04AtanArgument : Rat := ((34538478439386473249741 : Rat) / 197615515650000000000)
theorem q11EdgeS000G022082F04U_exact : q11EdgeS000G022082X + frequencyEdge 4 = q11EdgeS000G022082F04U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 2 + (9 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (34538478439386473249741 : Int) * 5001489364887230045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G022082X + frequencyEdge 4) = N3.frac (34538478439386473249741) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082F04U = N3.frac (34538478439386473249741) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34538478439386473249741 : Int) * 5001489364887230045000 = (34538478439386473249741 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X + frequencyEdge 4) = q11EdgeS000G022082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082F04LogArgument_exact : q11EdgeS000G022082F04U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082F04LogArgument := by
  have hBridge1 : q11EdgeS000G022082F04U = N3.frac (34538478439386473249741) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34538478439386473249741 : Int) * (34538478439386473249741 : Int) * (25014895867080067763764659912750702025000000 : Int) = (1192906492907964272728008943241363369356567081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082F04U * q11EdgeS000G022082F04U) = N3.frac (1192906492907964272728008943241363369356567081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04U ^ 2) = (q11EdgeS000G022082F04U * q11EdgeS000G022082F04U) := pow_two q11EdgeS000G022082F04U
  have hBridge8 : (q11EdgeS000G022082F04U ^ 2) = N3.frac (1192906492907964272728008943241363369356567081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192906492907964272728008943241363369356567081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (1192945544799989888122931443241363369356567081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082F04U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (1192945544799989888122931443241363369356567081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082F04LogArgument = N3.frac (1192945544799989888122931443241363369356567081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192945544799989888122931443241363369356567081 : Int) * 25014895867080067763764659912750702025000000 = (1192945544799989888122931443241363369356567081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082F04U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082F04AtanArgument_exact : q11EdgeS000G022082F04U / q11EdgeS000G022082Y = q11EdgeS000G022082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G022082F04U = N3.frac (34538478439386473249741) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34538478439386473249741 : Int) * 1000297872977446009 * (197615515650000000000 : Int) = (34538478439386473249741 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082F04U / q11EdgeS000G022082Y) = N3.frac (34538478439386473249741) (197615515650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082F04AtanArgument = N3.frac (34538478439386473249741) (197615515650000000000) := rfl
  have hInt10 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34538478439386473249741 : Int) * 197615515650000000000 = (34538478439386473249741 : Int) * 197615515650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082F04U / q11EdgeS000G022082Y) = q11EdgeS000G022082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082F04LogK : Int := 6
def q11EdgeS000G022082F04LogDown : Rat := ((102412221263 : Rat) / 137438953472)
def q11EdgeS000G022082F04LogUp : Rat := ((819297770105 : Rat) / 1099511627776)
def q11EdgeS000G022082F04LogY : Rat := ((-35026732209 : Rat) / 239851174735)
theorem q11EdgeS000G022082F04LogK_exact : logRed q11EdgeS000G022082F04LogArgument = q11EdgeS000G022082F04LogK := by
  have hBridge1 : q11EdgeS000G022082F04LogArgument = N3.frac (1192945544799989888122931443241363369356567081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2830548750735937897126452519173413309592679 : Int) * 1192945544799989888122931443241363369356567081 + (134987190811111206252392556997115395520778154 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082F04LogArgument.num = (1192945544799989888122931443241363369356567081 : Int) ∧ q11EdgeS000G022082F04LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (-2830548750735937897126452519173413309592679) (134987190811111206252392556997115395520778154) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192945544799989888122931443241363369356567081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192945544799989888122931443241363369356567081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192945544799989888122931443241363369356567081 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1192945544799989888122931443241363369356567081 : Int) * 1 * (800476667746562168440469117208022464800000000 : Int) = (1192945544799989888122931443241363369356567081 : Int) * 25014895867080067763764659912750702025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192945544799989888122931443241363369356567081) (800476667746562168440469117208022464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800476667746562168440469117208022464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800476667746562168440469117208022464799999999 rfl
  have hInt41 : (4 : Int) * 800476667746562168440469117208022464800000000 < (1192945544799989888122931443241363369356567081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376929963413720990606917860892000248869701242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G022082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G022082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192945544799989888122931443241363369356567081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G022082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G022082F04LogDown_exact : rdn (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK) = q11EdgeS000G022082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogArgument = N3.frac (1192945544799989888122931443241363369356567081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600953335493124336880938234416044929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192945544799989888122931443241363369356567081 : Int) * 1 * (1600953335493124336880938234416044929600000000 : Int) = (1192945544799989888122931443241363369356567081 : Int) * 25014895867080067763764659912750702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK) = N3.frac (1192945544799989888122931443241363369356567081) (1600953335493124336880938234416044929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600953335493124336880938234416044929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819297770104 : Int) * 1600953335493124336880938234416044929600000000 ≤ (1192945544799989888122931443241363369356567081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1086247807818098350743952474383324307246841856 rfl
  have hInt18 : (1192945544799989888122931443241363369356567081 : Int) * 1099511627776 < ((819297770104 : Int)+1) * 1600953335493124336880938234416044929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514705527675025986136985760032720622353158143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK)) = N3.frac (819297770104) 1099511627776 := root129_rdn_cert (819297770104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F04LogDown = N3.frac (102412221263) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819297770104 : Int) * 137438953472 = (102412221263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK)) = q11EdgeS000G022082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F04LogUp_exact : rup (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK) = q11EdgeS000G022082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogArgument = N3.frac (1192945544799989888122931443241363369356567081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600953335493124336880938234416044929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192945544799989888122931443241363369356567081 : Int) * 1 * (1600953335493124336880938234416044929600000000 : Int) = (1192945544799989888122931443241363369356567081 : Int) * 25014895867080067763764659912750702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK) = N3.frac (1192945544799989888122931443241363369356567081) (1600953335493124336880938234416044929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600953335493124336880938234416044929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819297770105 : Int)-1) * 1600953335493124336880938234416044929600000000 < (1192945544799989888122931443241363369356567081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086247807818098350743952474383324307246841855 rfl
  have hInt18 : (1192945544799989888122931443241363369356567081 : Int) * 1099511627776 ≤ (819297770105 : Int) * 1600953335493124336880938234416044929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514705527675025986136985760032720622353158144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK)) = N3.frac (819297770105) 1099511627776 := root129_rup_cert (819297770105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F04LogUp = N3.frac (819297770105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819297770105 : Int) * 1099511627776 = (819297770105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082F04LogArgument / pow2z q11EdgeS000G022082F04LogK)) = q11EdgeS000G022082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F04LogY_exact : logCoordinate q11EdgeS000G022082F04LogDown = q11EdgeS000G022082F04LogY := by
  have hBridge1 : q11EdgeS000G022082F04LogDown = N3.frac (102412221263) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102412221263 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35026732209 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082F04LogDown - (1 : Rat)) = N3.frac (-35026732209) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102412221263 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239851174735 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082F04LogDown + (1 : Rat)) = N3.frac (239851174735) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35026732209 : Int) * 137438953472 * (239851174735 : Int) = (-35026732209 : Int) * 137438953472 * (239851174735 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082F04LogDown - (1 : Rat)) / (q11EdgeS000G022082F04LogDown + (1 : Rat))) = N3.frac (-35026732209) (239851174735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082F04LogDown = ((q11EdgeS000G022082F04LogDown - (1 : Rat)) / (q11EdgeS000G022082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082F04LogDown = N3.frac (-35026732209) (239851174735) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt23 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35026732209 : Int) * 239851174735 = (-35026732209 : Int) * 239851174735 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082F04LogDown = q11EdgeS000G022082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082F04LogH0 : Rat := ((6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676 : Rat) / 6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875)
def q11EdgeS000G022082F04LogH1 : Rat := ((122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563 : Rat) / 361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625)
def q11EdgeS000G022082F04LogH2 : Rat := ((425352996949676230255220369787364571725596847898907610996730354730016 : Rat) / 2094323589455865256152902657390594042536426733074656944780883475296875)
def q11EdgeS000G022082F04LogH3 : Rat := ((37019309714623264688262721346662318991639595127 : Rat) / 254834442144049675720582219059138541200191898125)
def q11EdgeS000G022082F04LogH4 : Rat := ((643856293962523507699604 : Rat) / 5695330016154190729702275)
def q11EdgeS000G022082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F04LogP1 : Rat := ((1226871969240998019681 : Rat) / 57528586021759502320225)
def q11EdgeS000G022082F04LogP2 : Rat := ((1505214828909284390920338489268163663341761 : Rat) / 3309538209662982801566002844923877158444050625)
def q11EdgeS000G022082F04LogP3 : Rat := ((1846705881274685656031014171881563155598190151822175775707198241 : Rat) / 190393053586896841468445696126417640230584248461332449525534861390625)
def q11EdgeS000G022082F04LogP4 : Rat := ((2265671681168406280991282225222488573248107798576378827342813769015131332377886581121 : Rat) / 10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625)
def q11EdgeS000G022082F04LogP5 : Rat := ((2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401 : Rat) / 630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625)
def q11EdgeS000G022082F04LogP6 : Rat := ((3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081 : Rat) / 36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625)
theorem q11EdgeS000G022082F04LogH6_exact : hsum (q11EdgeS000G022082F04LogY ^ 2) 6 0 = q11EdgeS000G022082F04LogH6 := by
  have hBridge1 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt2 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge6 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge8 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082F04LogH5_exact : hsum (q11EdgeS000G022082F04LogY ^ 2) 5 1 = q11EdgeS000G022082F04LogH5 := by
  have hBridge1 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt2 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge6 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge8 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226871969240998019681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57528586021759502320225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH6)) = q11EdgeS000G022082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 5 0 q11EdgeS000G022082F04LogH6 q11EdgeS000G022082F04LogH5 q11EdgeS000G022082F04LogH6_exact hBridge32
theorem q11EdgeS000G022082F04LogH4_exact : hsum (q11EdgeS000G022082F04LogY ^ 2) 4 2 = q11EdgeS000G022082F04LogH4 := by
  have hBridge1 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt2 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge6 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge8 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogH4 = N3.frac (643856293962523507699604) (5695330016154190729702275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (632814446239354525522475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226871969240998019681 : Int) * (1 : Int) * (632814446239354525522475 : Int) = (1226871969240998019681 : Int) * 57528586021759502320225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH5) = N3.frac (1226871969240998019681) (632814446239354525522475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (632814446239354525522475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5695330016154190729702275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 632814446239354525522475 + (1226871969240998019681 : Int) * 9) * (5695330016154190729702275 : Int) = (643856293962523507699604 : Int) * 9 * 632814446239354525522475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH5)) = N3.frac (643856293962523507699604) (5695330016154190729702275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5695330016154190729702275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5695330016154190729702275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (643856293962523507699604 : Int) * 5695330016154190729702275 = (643856293962523507699604 : Int) * 5695330016154190729702275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH5)) = q11EdgeS000G022082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 4 1 q11EdgeS000G022082F04LogH5 q11EdgeS000G022082F04LogH4 q11EdgeS000G022082F04LogH5_exact hBridge32
theorem q11EdgeS000G022082F04LogH3_exact : hsum (q11EdgeS000G022082F04LogY ^ 2) 3 3 = q11EdgeS000G022082F04LogH3 := by
  have hBridge1 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt2 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge6 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge8 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogH3 = N3.frac (37019309714623264688262721346662318991639595127) (254834442144049675720582219059138541200191898125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F04LogH4 = N3.frac (643856293962523507699604) (5695330016154190729702275) := rfl
  have hInt19 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5695330016154190729702275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36404920306292810817226031294162648742884556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226871969240998019681 : Int) * (643856293962523507699604 : Int) * (36404920306292810817226031294162648742884556875 : Int) = (87769915475779124433812864642810035536434036 : Int) * 57528586021759502320225 * 5695330016154190729702275 := rfl
  have hBridge23 : ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH4) = N3.frac (87769915475779124433812864642810035536434036) (36404920306292810817226031294162648742884556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36404920306292810817226031294162648742884556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (254834442144049675720582219059138541200191898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36404920306292810817226031294162648742884556875 + (87769915475779124433812864642810035536434036 : Int) * 7) * (254834442144049675720582219059138541200191898125 : Int) = (37019309714623264688262721346662318991639595127 : Int) * 7 * 36404920306292810817226031294162648742884556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH4)) = N3.frac (37019309714623264688262721346662318991639595127) (254834442144049675720582219059138541200191898125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254834442144049675720582219059138541200191898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (254834442144049675720582219059138541200191898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37019309714623264688262721346662318991639595127 : Int) * 254834442144049675720582219059138541200191898125 = (37019309714623264688262721346662318991639595127 : Int) * 254834442144049675720582219059138541200191898125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH4)) = q11EdgeS000G022082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 3 2 q11EdgeS000G022082F04LogH4 q11EdgeS000G022082F04LogH3 q11EdgeS000G022082F04LogH4_exact hBridge32
theorem q11EdgeS000G022082F04LogH2_exact : hsum (q11EdgeS000G022082F04LogY ^ 2) 2 4 = q11EdgeS000G022082F04LogH2 := by
  have hBridge1 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt2 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge6 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge8 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogH2 = N3.frac (425352996949676230255220369787364571725596847898907610996730354730016) (2094323589455865256152902657390594042536426733074656944780883475296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F04LogH3 = N3.frac (37019309714623264688262721346662318991639595127) (254834442144049675720582219059138541200191898125) := rfl
  have hInt19 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (254834442144049675720582219059138541200191898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226871969240998019681 : Int) * (37019309714623264688262721346662318991639595127 : Int) * (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) = (6488279058503179024639838309245763218311501283976222040553659670641 : Int) * 57528586021759502320225 * 254834442144049675720582219059138541200191898125 := rfl
  have hBridge23 : ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH3) = N3.frac (6488279058503179024639838309245763218311501283976222040553659670641) (2094323589455865256152902657390594042536426733074656944780883475296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2094323589455865256152902657390594042536426733074656944780883475296875 + (6488279058503179024639838309245763218311501283976222040553659670641 : Int) * 5) * (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) = (425352996949676230255220369787364571725596847898907610996730354730016 : Int) * 5 * 2094323589455865256152902657390594042536426733074656944780883475296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH3)) = N3.frac (425352996949676230255220369787364571725596847898907610996730354730016) (2094323589455865256152902657390594042536426733074656944780883475296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (425352996949676230255220369787364571725596847898907610996730354730016 : Int) * 2094323589455865256152902657390594042536426733074656944780883475296875 = (425352996949676230255220369787364571725596847898907610996730354730016 : Int) * 2094323589455865256152902657390594042536426733074656944780883475296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH3)) = q11EdgeS000G022082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 2 3 q11EdgeS000G022082F04LogH3 q11EdgeS000G022082F04LogH2 q11EdgeS000G022082F04LogH3_exact hBridge32
theorem q11EdgeS000G022082F04LogH1_exact : hsum (q11EdgeS000G022082F04LogY ^ 2) 1 5 = q11EdgeS000G022082F04LogH1 := by
  have hBridge1 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt2 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge6 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge8 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogH1 = N3.frac (122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563) (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F04LogH2 = N3.frac (425352996949676230255220369787364571725596847898907610996730354730016) (2094323589455865256152902657390594042536426733074656944780883475296875) := rfl
  have hInt19 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2094323589455865256152902657390594042536426733074656944780883475296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120483474773411876597071140061817374298003682759046886310743020702700692653697713033191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226871969240998019681 : Int) * (425352996949676230255220369787364571725596847898907610996730354730016 : Int) * (120483474773411876597071140061817374298003682759046886310743020702700692653697713033191796875 : Int) = (521853668990209500455969992715557569764832117323773818934057122803073907377378507409444896 : Int) * 57528586021759502320225 * 2094323589455865256152902657390594042536426733074656944780883475296875 := rfl
  have hBridge23 : ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH2) = N3.frac (521853668990209500455969992715557569764832117323773818934057122803073907377378507409444896) (120483474773411876597071140061817374298003682759046886310743020702700692653697713033191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120483474773411876597071140061817374298003682759046886310743020702700692653697713033191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120483474773411876597071140061817374298003682759046886310743020702700692653697713033191796875 + (521853668990209500455969992715557569764832117323773818934057122803073907377378507409444896 : Int) * 3) * (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 : Int) = (122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563 : Int) * 3 * 120483474773411876597071140061817374298003682759046886310743020702700692653697713033191796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH2)) = N3.frac (122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563) (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563 : Int) * 361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 = (122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563 : Int) * 361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH2)) = q11EdgeS000G022082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 1 4 q11EdgeS000G022082F04LogH2 q11EdgeS000G022082F04LogH1 q11EdgeS000G022082F04LogH2_exact hBridge32
theorem q11EdgeS000G022082F04LogH0_exact : hsum (q11EdgeS000G022082F04LogY ^ 2) 0 6 = q11EdgeS000G022082F04LogH0 := by
  have hBridge1 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt2 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge6 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge8 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F04LogH0 = N3.frac (6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676) (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F04LogH1 = N3.frac (122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563) (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625) := rfl
  have hInt19 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226871969240998019681 : Int) * (122049035780382505098439050039964047007298179111018207767545192071109914375829848555420131563 : Int) * (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) = (49912846957280970510107384102147305354987557871082277959550631070759337312502014867473523035267749277547827763801 : Int) * 57528586021759502320225 * 361450424320235629791213420185452122894011048277140658932229062108102077961093139099575390625 := rfl
  have hBridge23 : ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH1) = N3.frac (49912846957280970510107384102147305354987557871082277959550631070759337312502014867473523035267749277547827763801) (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 + (49912846957280970510107384102147305354987557871082277959550631070759337312502014867473523035267749277547827763801 : Int) * 1) * (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) = (6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676 : Int) * 1 * 6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH1)) = N3.frac (6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676) (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676 : Int) * 6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 = (6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676 : Int) * 6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F04LogY ^ 2) * q11EdgeS000G022082F04LogH1)) = q11EdgeS000G022082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 0 5 q11EdgeS000G022082F04LogH1 q11EdgeS000G022082F04LogH0 q11EdgeS000G022082F04LogH1_exact hBridge32
theorem q11EdgeS000G022082F04LogP0_exact : (q11EdgeS000G022082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F04LogP0 := by
  have hBridge1 : q11EdgeS000G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082F04LogP1_exact : (q11EdgeS000G022082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F04LogP1 := by
  have hBridge1 : q11EdgeS000G022082F04LogP1 = N3.frac (1226871969240998019681) (57528586021759502320225) := rfl
  have hBridge2 : q11EdgeS000G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt4 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge8 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge10 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1226871969240998019681 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 1 * 57528586021759502320225 := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogP0 * (q11EdgeS000G022082F04LogY ^ 2)) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1226871969240998019681 : Int) * 57528586021759502320225 = (1226871969240998019681 : Int) * 57528586021759502320225 := rfl
  have hBridge19 : (q11EdgeS000G022082F04LogP0 * (q11EdgeS000G022082F04LogY ^ 2)) = q11EdgeS000G022082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 0 q11EdgeS000G022082F04LogP0 q11EdgeS000G022082F04LogP1 q11EdgeS000G022082F04LogP0_exact hBridge19
theorem q11EdgeS000G022082F04LogP2_exact : (q11EdgeS000G022082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F04LogP2 := by
  have hBridge1 : q11EdgeS000G022082F04LogP2 = N3.frac (1505214828909284390920338489268163663341761) (3309538209662982801566002844923877158444050625) := rfl
  have hBridge2 : q11EdgeS000G022082F04LogP1 = N3.frac (1226871969240998019681) (57528586021759502320225) := rfl
  have hBridge3 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt4 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge8 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge10 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge9.trans hBridge8
  have hInt11 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3309538209662982801566002844923877158444050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1226871969240998019681 : Int) * (1226871969240998019681 : Int) * (3309538209662982801566002844923877158444050625 : Int) = (1505214828909284390920338489268163663341761 : Int) * 57528586021759502320225 * 57528586021759502320225 := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogP1 * (q11EdgeS000G022082F04LogY ^ 2)) = N3.frac (1505214828909284390920338489268163663341761) (3309538209662982801566002844923877158444050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3309538209662982801566002844923877158444050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3309538209662982801566002844923877158444050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1505214828909284390920338489268163663341761 : Int) * 3309538209662982801566002844923877158444050625 = (1505214828909284390920338489268163663341761 : Int) * 3309538209662982801566002844923877158444050625 := rfl
  have hBridge19 : (q11EdgeS000G022082F04LogP1 * (q11EdgeS000G022082F04LogY ^ 2)) = q11EdgeS000G022082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 1 q11EdgeS000G022082F04LogP1 q11EdgeS000G022082F04LogP2 q11EdgeS000G022082F04LogP1_exact hBridge19
theorem q11EdgeS000G022082F04LogP3_exact : (q11EdgeS000G022082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F04LogP3 := by
  have hBridge1 : q11EdgeS000G022082F04LogP3 = N3.frac (1846705881274685656031014171881563155598190151822175775707198241) (190393053586896841468445696126417640230584248461332449525534861390625) := rfl
  have hBridge2 : q11EdgeS000G022082F04LogP2 = N3.frac (1505214828909284390920338489268163663341761) (3309538209662982801566002844923877158444050625) := rfl
  have hBridge3 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt4 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge8 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge10 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge9.trans hBridge8
  have hInt11 : (3309538209662982801566002844923877158444050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (190393053586896841468445696126417640230584248461332449525534861390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1505214828909284390920338489268163663341761 : Int) * (1226871969240998019681 : Int) * (190393053586896841468445696126417640230584248461332449525534861390625 : Int) = (1846705881274685656031014171881563155598190151822175775707198241 : Int) * 3309538209662982801566002844923877158444050625 * 57528586021759502320225 := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogP2 * (q11EdgeS000G022082F04LogY ^ 2)) = N3.frac (1846705881274685656031014171881563155598190151822175775707198241) (190393053586896841468445696126417640230584248461332449525534861390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190393053586896841468445696126417640230584248461332449525534861390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (190393053586896841468445696126417640230584248461332449525534861390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1846705881274685656031014171881563155598190151822175775707198241 : Int) * 190393053586896841468445696126417640230584248461332449525534861390625 = (1846705881274685656031014171881563155598190151822175775707198241 : Int) * 190393053586896841468445696126417640230584248461332449525534861390625 := rfl
  have hBridge19 : (q11EdgeS000G022082F04LogP2 * (q11EdgeS000G022082F04LogY ^ 2)) = q11EdgeS000G022082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 2 q11EdgeS000G022082F04LogP2 q11EdgeS000G022082F04LogP3 q11EdgeS000G022082F04LogP2_exact hBridge19
theorem q11EdgeS000G022082F04LogP4_exact : (q11EdgeS000G022082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F04LogP4 := by
  have hBridge1 : q11EdgeS000G022082F04LogP4 = N3.frac (2265671681168406280991282225222488573248107798576378827342813769015131332377886581121) (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625) := rfl
  have hBridge2 : q11EdgeS000G022082F04LogP3 = N3.frac (1846705881274685656031014171881563155598190151822175775707198241) (190393053586896841468445696126417640230584248461332449525534861390625) := rfl
  have hBridge3 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt4 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge8 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge10 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge9.trans hBridge8
  have hInt11 : (190393053586896841468445696126417640230584248461332449525534861390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1846705881274685656031014171881563155598190151822175775707198241 : Int) * (1226871969240998019681 : Int) * (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 : Int) = (2265671681168406280991282225222488573248107798576378827342813769015131332377886581121 : Int) * 190393053586896841468445696126417640230584248461332449525534861390625 * 57528586021759502320225 := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogP3 * (q11EdgeS000G022082F04LogY ^ 2)) = N3.frac (2265671681168406280991282225222488573248107798576378827342813769015131332377886581121) (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2265671681168406280991282225222488573248107798576378827342813769015131332377886581121 : Int) * 10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 = (2265671681168406280991282225222488573248107798576378827342813769015131332377886581121 : Int) * 10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 := rfl
  have hBridge19 : (q11EdgeS000G022082F04LogP3 * (q11EdgeS000G022082F04LogY ^ 2)) = q11EdgeS000G022082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 3 q11EdgeS000G022082F04LogP3 q11EdgeS000G022082F04LogP4 q11EdgeS000G022082F04LogP3_exact hBridge19
theorem q11EdgeS000G022082F04LogP5_exact : (q11EdgeS000G022082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F04LogP5 := by
  have hBridge1 : q11EdgeS000G022082F04LogP5 = N3.frac (2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401) (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625) := rfl
  have hBridge2 : q11EdgeS000G022082F04LogP4 = N3.frac (2265671681168406280991282225222488573248107798576378827342813769015131332377886581121) (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625) := rfl
  have hBridge3 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt4 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge8 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge10 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge9.trans hBridge8
  have hInt11 : (10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2265671681168406280991282225222488573248107798576378827342813769015131332377886581121 : Int) * (1226871969240998019681 : Int) * (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 : Int) = (2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401 : Int) * 10953043161219261508824649096528852208909425705367898755522092791154608423063428457562890625 * 57528586021759502320225 := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogP4 * (q11EdgeS000G022082F04LogY ^ 2)) = N3.frac (2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401) (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401 : Int) * 630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 = (2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401 : Int) * 630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 := rfl
  have hBridge19 : (q11EdgeS000G022082F04LogP4 * (q11EdgeS000G022082F04LogY ^ 2)) = q11EdgeS000G022082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 4 q11EdgeS000G022082F04LogP4 q11EdgeS000G022082F04LogP5 q11EdgeS000G022082F04LogP4_exact hBridge19
theorem q11EdgeS000G022082F04LogP6_exact : (q11EdgeS000G022082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F04LogP6 := by
  have hBridge1 : q11EdgeS000G022082F04LogP6 = N3.frac (3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081) (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625) := rfl
  have hBridge2 : q11EdgeS000G022082F04LogP5 = N3.frac (2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401) (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625) := rfl
  have hBridge3 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hInt4 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge8 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge10 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge9.trans hBridge8
  have hInt11 : (630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2779689077128645222960649629475157068844501516143102382129308695205580502187077570665805160055184561042401 : Int) * (1226871969240998019681 : Int) * (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 : Int) = (3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081 : Int) * 630113085700246918646983674010713362110126872535288590249170740243933798082905275814104103653589261503545400390625 * 57528586021759502320225 := rfl
  have hBridge15 : (q11EdgeS000G022082F04LogP5 * (q11EdgeS000G022082F04LogY ^ 2)) = N3.frac (3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081) (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081 : Int) * 36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 = (3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081 : Int) * 36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 := rfl
  have hBridge19 : (q11EdgeS000G022082F04LogP5 * (q11EdgeS000G022082F04LogY ^ 2)) = q11EdgeS000G022082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04LogY ^ 2) 5 q11EdgeS000G022082F04LogP5 q11EdgeS000G022082F04LogP6 q11EdgeS000G022082F04LogP5_exact hBridge19
def q11EdgeS000G022082F04LogPositive : QI := ⟨((531161600747 : Rat) / 137438953472), ((531161600755 : Rat) / 137438953472)⟩
theorem q11EdgeS000G022082F04LogPositive_exact : logPos q11EdgeS000G022082F04LogArgument q11EdgeS000G022082F04LogK = q11EdgeS000G022082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082F04LogArgument q11EdgeS000G022082F04LogK q11EdgeS000G022082F04LogDown q11EdgeS000G022082F04LogUp q11EdgeS000G022082F04LogY q11EdgeS000G022082F04LogH0 q11EdgeS000G022082F04LogP6 q11EdgeS000G022082F04LogPositive
    q11EdgeS000G022082F04LogDown_exact q11EdgeS000G022082F04LogUp_exact q11EdgeS000G022082F04LogY_exact q11EdgeS000G022082F04LogH0_exact q11EdgeS000G022082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F04LogDown = N3.frac (102412221263) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G022082F04LogUp = N3.frac (819297770105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082F04LogY = N3.frac (-35026732209) (239851174735) := rfl
  have hBridge7 : q11EdgeS000G022082F04LogH0 = N3.frac (6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676) (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875) := rfl
  have hBridge8 : q11EdgeS000G022082F04LogP6 = N3.frac (3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081) (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102412221263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102412221262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239851174735 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239851174734 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35026732209 : Int) * 1 < (0 : Int) * 239851174735 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35026732208 rfl
  have hBridge16 : q11EdgeS000G022082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082F04LogY) = N3.frac (35026732209) (239851174735) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35026732209) (239851174735))
  have hInt18 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35026732209 : Int) * (6981156789659997075626927798219994288566383155759256770700428773754031116224460048822618663224749625816547232060676 : Int) * (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 : Int) = (-244527109380462857727707520777629726815124173316467822980194036019760695542247517265728929658898861524549152858389477491513284 : Int) * 239851174735 * 6931243942702716105116820414117846983211395597888174492740878142683271778911958033955145140189481876538999404296875 := rfl
  have hBridge22 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0) = N3.frac (-244527109380462857727707520777629726815124173316467822980194036019760695542247517265728929658898861524549152858389477491513284) (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-244527109380462857727707520777629726815124173316467822980194036019760695542247517265728929658898861524549152858389477491513284 : Int) * (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 : Int) = (-489054218760925715455415041555259453630248346632935645960388072039521391084495034531457859317797723049098305716778954983026568 : Int) * 1 * 1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) = N3.frac (-489054218760925715455415041555259453630248346632935645960388072039521391084495034531457859317797723049098305716778954983026568) (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8694488721340024071229844832988055901584106383336400184799612816925862642121104283002153768849430462754353713563018967599388538406496654085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35026732209 : Int) * (3410322611934513393913086188845243662130321390911926753647665098596488530120347585685604201606455811301181931245752902073494081 : Int) * (8694488721340024071229844832988055901584106383336400184799612816925862642121104283002153768849430462754353713563018967599388538406496654085693359375 : Int) = (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929 : Int) * 239851174735 * 36249514854142972230916661026075736645835387691900103983868915266523606514539109551391681945974315858313170306612044318113431308837890625 := rfl
  have hBridge32 : ((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) = N3.frac (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929) (8694488721340024071229844832988055901584106383336400184799612816925862642121104283002153768849430462754353713563018967599388538406496654085693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239851174735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35026732209 : Int) * (-35026732209 : Int) * (57528586021759502320225 : Int) = (1226871969240998019681 : Int) * 239851174735 * 239851174735 := rfl
  have hBridge37 : (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) = N3.frac (1226871969240998019681) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082F04LogY ^ 2) = (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogY) := pow_two q11EdgeS000G022082F04LogY
  have hBridge39 : (q11EdgeS000G022082F04LogY ^ 2) = N3.frac (1226871969240998019681) (57528586021759502320225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57528586021759502320225 - (1226871969240998019681 : Int) * 1) * (57528586021759502320225 : Int) = (56301714052518504300544 : Int) * 1 * 57528586021759502320225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2)) = N3.frac (56301714052518504300544) (57528586021759502320225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8694488721340024071229844832988055901584106383336400184799612816925862642121104283002153768849430462754353713563018967599388538406496654085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57528586021759502320225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8509067433650814966123968619093674996448054981283176650832113832455548518615005783900864321685240119865340742539482569756306771037021798400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56301714052518504300544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929 : Int) * 57528586021759502320225 * (8509067433650814966123968619093674996448054981283176650832113832455548518615005783900864321685240119865340742539482569756306771037021798400000000000 : Int) = (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929 : Int) * 8694488721340024071229844832988055901584106383336400184799612816925862642121104283002153768849430462754353713563018967599388538406496654085693359375 * (56301714052518504300544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))) = N3.frac (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929) (8509067433650814966123968619093674996448054981283176650832113832455548518615005783900864321685240119865340742539482569756306771037021798400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8509067433650814966123968619093674996448054981283176650832113832455548518615005783900864321685240119865340742539482569756306771037021798400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929 : Int) * (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 : Int) = (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929 : Int) * 1 * 8509067433650814966123968619093674996448054981283176650832113832455548518615005783900864321685240119865340742539482569756306771037021798400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2)))) = N3.frac (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929) (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G022082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G022082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G022082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819297770105 : Int) * 137438953472 - (102412221263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G022082F04LogUp - q11EdgeS000G022082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819297770104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102412221263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (819297770104 : Int) = (1 : Int) * 1099511627776 * (102412221263 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082F04LogUp - q11EdgeS000G022082F04LogDown) / q11EdgeS000G022082F04LogDown) = N3.frac (1) (819297770104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (850906743365081496612396861909367499644805498128317665083211383245554851861500578390086432168524011986534074253948256975630677103702179840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-489054218760925715455415041555259453630248346632935645960388072039521391084495034531457859317797723049098305716778954983026568 : Int) * 4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 - (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929 : Int) * 1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125) * (850906743365081496612396861909367499644805498128317665083211383245554851861500578390086432168524011986534074253948256975630677103702179840000000000 : Int) = (-250314461668031128629551169028427733397836680055743332588729846627600310780241450984023981534997012385363357118915068578562490003657730057272246013 : Int) * 1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 * 4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) = N3.frac (-250314461668031128629551169028427733397836680055743332588729846627600310780241450984023981534997012385363357118915068578562490003657730057272246013) (850906743365081496612396861909367499644805498128317665083211383245554851861500578390086432168524011986534074253948256975630677103702179840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (850906743365081496612396861909367499644805498128317665083211383245554851861500578390086432168524011986534074253948256975630677103702179840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-250314461668031128629551169028427733397836680055743332588729846627600310780241450984023981534997012385363357118915068578562490003657730057272246013 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 850906743365081496612396861909367499644805498128317665083211383245554851861500578390086432168524011986534074253948256975630677103702179840000000000) * (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 : Int) = (160571640567855273859582894565226427897260476171744833352949544105656635649372680428970769517949886501709812168909091544244344064874841784947229888054544791 : Int) * 850906743365081496612396861909367499644805498128317665083211383245554851861500578390086432168524011986534074253948256975630677103702179840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) + ((q11EdgeS000G022082F04LogK : Rat) * L2.lo)) = N3.frac (160571640567855273859582894565226427897260476171744833352949544105656635649372680428970769517949886501709812168909091544244344064874841784947229888054544791) (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (386775792438673407551089482686076136202184317331053484128732446929797659937045717450039287349329096357515488297249207716195762319864627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-489054218760925715455415041555259453630248346632935645960388072039521391084495034531457859317797723049098305716778954983026568 : Int) * 4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 + (119452456874527628093317400557418752696793241818576464704239479346654785492265445425809340036034575308038335350934436669512878012133554929 : Int) * 1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125) * (386775792438673407551089482686076136202184317331053484128732446929797659937045717450039287349329096357515488297249207716195762319864627200000000000 : Int) = (-113779300736477339036245508086863987806758717716830016300590573066320235927990698539599001529396943804977057725318061108267597879932990387463101837 : Int) * 1662467002032099488687473120734194777652229056992286337248562352478067681205306334583162580171873488578871243162070675439453125 * 4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) = N3.frac (-113779300736477339036245508086863987806758717716830016300590573066320235927990698539599001529396943804977057725318061108267597879932990387463101837) (386775792438673407551089482686076136202184317331053484128732446929797659937045717450039287349329096357515488297249207716195762319864627200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (386775792438673407551089482686076136202184317331053484128732446929797659937045717450039287349329096357515488297249207716195762319864627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819297770104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-113779300736477339036245508086863987806758717716830016300590573066320235927990698539599001529396943804977057725318061108267597879932990387463101837 : Int) * 819297770104 + (1 : Int) * 386775792438673407551089482686076136202184317331053484128732446929797659937045717450039287349329096357515488297249207716195762319864627200000000000) * (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 : Int) = (-1251572308096057826559131837794681306588213221373195404425563365589340630170144865573369857137041787619046417020319994732051971458424289462094120207 : Int) * 386775792438673407551089482686076136202184317331053484128732446929797659937045717450039287349329096357515488297249207716195762319864627200000000000 * 819297770104 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) + ((q11EdgeS000G022082F04LogUp - q11EdgeS000G022082F04LogDown) / q11EdgeS000G022082F04LogDown)) = N3.frac (-1251572308096057826559131837794681306588213221373195404425563365589340630170144865573369857137041787619046417020319994732051971458424289462094120207) (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1251572308096057826559131837794681306588213221373195404425563365589340630170144865573369857137041787619046417020319994732051971458424289462094120207 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000) * (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 : Int) = (160571640570239041599955464971949179902136863718256574402826790516716308048626183659870346628240787787446852808941426197763450517877603587032542682694301289 : Int) * 4254533716825407483061984309546837498224027490641588325416056916227774259307502891950432160842620059932670371269741284878153385518510899200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) + ((q11EdgeS000G022082F04LogUp - q11EdgeS000G022082F04LogDown) / q11EdgeS000G022082F04LogDown)) + ((q11EdgeS000G022082F04LogK : Rat) * L2.hi)) = N3.frac (160571640570239041599955464971949179902136863718256574402826790516716308048626183659870346628240787787446852808941426197763450517877603587032542682694301289) (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249292805976 : Int) * 41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 ≤ (160571640567855273859582894565226427897260476171744833352949544105656635649372680428970769517949886501709812168909091544244344064874841784947229888054544791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29486187555322734732287314568324644592177581567851639125988558213795730181023777598446044188603328314809255068707430604312319581043060476930801027111714816 rfl
  have hInt115 : (160571640567855273859582894565226427897260476171744833352949544105656635649372680428970769517949886501709812168909091544244344064874841784947229888054544791 : Int) * 1099511627776 < ((4249292805976 : Int)+1) * 41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12061993273050385219489875954593690351416436895445121864402622608741127820026055330757394882125383207970729025723636630825897074411147523069198972888285183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) + ((q11EdgeS000G022082F04LogK : Rat) * L2.lo))) = N3.frac (4249292805976) 1099511627776 := root129_rdn_cert (4249292805976 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249292806040 : Int)-1) * 41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 < (160571640570239041599955464971949179902136863718256574402826790516716308048626183659870346628240787787446852808941426197763450517877603587032542682694301289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32931143824778418367223742040473904077493730826486103140218575166492380791753512384608536295559348398687401283915897648696942321845378533409075667365003263 rfl
  have hInt119 : (160571640570239041599955464971949179902136863718256574402826790516716308048626183659870346628240787787446852808941426197763450517877603587032542682694301289 : Int) * 1099511627776 ≤ (4249292806040 : Int) * 41548180828373119951777190522918334943594018463296760990391180822536858001049832929203439070728711522779984094431067235138216655454208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8617037003594701584553448482444430866100287636810657850172605656044477209296320544594902775169363124092582810515169586441274333608829466590924332634996736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) + ((q11EdgeS000G022082F04LogUp - q11EdgeS000G022082F04LogDown) / q11EdgeS000G022082F04LogDown)) + ((q11EdgeS000G022082F04LogK : Rat) * L2.hi))) = N3.frac (4249292806040) 1099511627776 := root129_rup_cert (4249292806040 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082F04LogPositive.lo = N3.frac (531161600747) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G022082F04LogPositive.hi = N3.frac (531161600755) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249292805976 : Int) * 137438953472 = (531161600747 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) + ((q11EdgeS000G022082F04LogK : Rat) * L2.lo))) = q11EdgeS000G022082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249292806040 : Int) * 137438953472 = (531161600755 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082F04LogY * q11EdgeS000G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F04LogY) * q11EdgeS000G022082F04LogP6) / ((1 : Rat) - (q11EdgeS000G022082F04LogY ^ 2))))) + ((q11EdgeS000G022082F04LogUp - q11EdgeS000G022082F04LogDown) / q11EdgeS000G022082F04LogDown)) + ((q11EdgeS000G022082F04LogK : Rat) * L2.hi))) = q11EdgeS000G022082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082F04LogValue : QI := ⟨((531161600747 : Rat) / 137438953472), ((531161600755 : Rat) / 137438953472)⟩
theorem q11EdgeS000G022082F04LogValue_exact : logI q11EdgeS000G022082F04LogArgument = q11EdgeS000G022082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082F04LogArgument q11EdgeS000G022082F04LogK q11EdgeS000G022082F04LogPositive q11EdgeS000G022082F04LogValue q11EdgeS000G022082F04LogK_exact q11EdgeS000G022082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F04LogArgument = N3.frac (1192945544799989888122931443241363369356567081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (1192945544799989888122931443241363369356567081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192945544799989888122931443241363369356567080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F04LogPositive.lo = N3.frac (531161600747) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G022082F04LogPositive.hi = N3.frac (531161600755) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G022082F04LogValue.lo = N3.frac (531161600747) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G022082F04LogValue.hi = N3.frac (531161600755) (137438953472) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (531161600747 : Int) * 137438953472 = (531161600747 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G022082F04LogPositive.lo = q11EdgeS000G022082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (531161600755 : Int) * 137438953472 = (531161600755 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G022082F04LogPositive.hi = q11EdgeS000G022082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082F04AtanMagnitude : Rat := ((34538478439386473249741 : Rat) / 197615515650000000000)
def q11EdgeS000G022082F04AtanReduced : Rat := ((197615515650000000000 : Rat) / 34538478439386473249741)
def q11EdgeS000G022082F04AtanRatio : Rat := ((197615515650000000000 : Rat) / 34538478439386473249741)
def q11EdgeS000G022082F04AtanDown : Rat := ((1572742685 : Rat) / 274877906944)
def q11EdgeS000G022082F04AtanUp : Rat := ((6290970741 : Rat) / 1099511627776)
def q11EdgeS000G022082F04AtanIndex : Nat := 0
theorem q11EdgeS000G022082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082F04AtanArgument = q11EdgeS000G022082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082F04AtanArgument = N3.frac (34538478439386473249741) (197615515650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (0 : Int) * 197615515650000000000 ≤ (34538478439386473249741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34538478439386473249741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082F04AtanMagnitude = N3.frac (34538478439386473249741) (197615515650000000000) := rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34538478439386473249741 : Int) * 197615515650000000000 = (34538478439386473249741 : Int) * 197615515650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082F04AtanArgument = q11EdgeS000G022082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082F04AtanMagnitude = q11EdgeS000G022082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G022082F04AtanMagnitude = N3.frac (34538478439386473249741) (197615515650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (1 : Int) * 197615515650000000000 < (34538478439386473249741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34340862923736473249740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197615515650000000000 * (34538478439386473249741 : Int) = (197615515650000000000 : Int) * 1 * (34538478439386473249741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082F04AtanMagnitude) = N3.frac (197615515650000000000) (34538478439386473249741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082F04AtanReduced = N3.frac (197615515650000000000) (34538478439386473249741) := rfl
  have hInt14 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197615515650000000000 : Int) * 34538478439386473249741 = (197615515650000000000 : Int) * 34538478439386473249741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082F04AtanMagnitude) = q11EdgeS000G022082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082F04AtanIndex_exact : atIdx q11EdgeS000G022082F04AtanReduced = q11EdgeS000G022082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G022082F04AtanReduced = N3.frac (197615515650000000000) (34538478439386473249741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34538478439386473249741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34538478439386473249740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197615515650000000000 : Int) * 8 < (1 : Int) * 34538478439386473249741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32957554314186473249740 rfl
  have hBridge13 : q11EdgeS000G022082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082F04AtanIndex]
theorem q11EdgeS000G022082F04AtanRatio_exact : (q11EdgeS000G022082F04AtanReduced - (q11EdgeS000G022082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082F04AtanReduced * ((q11EdgeS000G022082F04AtanIndex : Rat) / 4)) = q11EdgeS000G022082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G022082F04AtanReduced = N3.frac (197615515650000000000) (34538478439386473249741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197615515650000000000 : Int) * 1 - (0 : Int) * 34538478439386473249741) * (34538478439386473249741 : Int) = (197615515650000000000 : Int) * 34538478439386473249741 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082F04AtanReduced - ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (197615515650000000000) (34538478439386473249741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197615515650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34538478439386473249741 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082F04AtanReduced * ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082F04AtanReduced * ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197615515650000000000 : Int) * 1 * (34538478439386473249741 : Int) = (197615515650000000000 : Int) * 34538478439386473249741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F04AtanReduced - ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F04AtanReduced * ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197615515650000000000) (34538478439386473249741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082F04AtanRatio = N3.frac (197615515650000000000) (34538478439386473249741) := rfl
  have hInt35 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34538478439386473249741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197615515650000000000 : Int) * 34538478439386473249741 = (197615515650000000000 : Int) * 34538478439386473249741 := rfl
  have hBridge38 : ((q11EdgeS000G022082F04AtanReduced - ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F04AtanReduced * ((q11EdgeS000G022082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082F04AtanDown_exact : rdn q11EdgeS000G022082F04AtanRatio = q11EdgeS000G022082F04AtanDown := by
  have hBridge1 : q11EdgeS000G022082F04AtanRatio = N3.frac (197615515650000000000) (34538478439386473249741) := rfl
  have hInt2 : 0 < (34538478439386473249741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6290970740 : Int) * 34538478439386473249741 ≤ (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19823935928486656421660 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 < ((6290970740 : Int)+1) * 34538478439386473249741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14714542510899816828080 rfl
  have hBridge5 : (rdn q11EdgeS000G022082F04AtanRatio) = N3.frac (6290970740) 1099511627776 := root129_rdn_cert (6290970740 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6290970740 : Int) * 274877906944 = (1572742685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082F04AtanRatio) = q11EdgeS000G022082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082F04AtanUp_exact : rup q11EdgeS000G022082F04AtanRatio = q11EdgeS000G022082F04AtanUp := by
  have hBridge1 : q11EdgeS000G022082F04AtanRatio = N3.frac (197615515650000000000) (34538478439386473249741) := rfl
  have hInt2 : 0 < (34538478439386473249741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6290970741 : Int)-1) * 34538478439386473249741 < (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19823935928486656421659 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 ≤ (6290970741 : Int) * 34538478439386473249741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14714542510899816828081 rfl
  have hBridge5 : (rup q11EdgeS000G022082F04AtanRatio) = N3.frac (6290970741) 1099511627776 := root129_rup_cert (6290970741 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F04AtanUp = N3.frac (6290970741) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6290970741 : Int) * 1099511627776 = (6290970741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082F04AtanRatio) = q11EdgeS000G022082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082F04AtanH0 : Rat := ((1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G022082F04AtanH1 : Rat := ((7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G022082F04AtanH2 : Rat := ((298924898779692591571042542440160975012898279360246791178349504224563133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G022082F04AtanH3 : Rat := ((565175695870306873022336169104517830206269223279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G022082F04AtanH4 : Rat := ((831114239309078568527471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G022082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F04AtanP1 : Rat := ((2473519553221009225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G022082F04AtanP2 : Rat := ((6118298980166661087910597927535100625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G022082F04AtanP3 : Rat := ((15133732159894395915596040027556126607011159374428265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G022082F04AtanP4 : Rat := ((37433582410708405128365979180679784186944807787264979119009141428875390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G022082F04AtanP5 : Rat := ((92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G022082F04AtanP6 : Rat := ((229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G022082F04AtanH6_exact : hsum (-q11EdgeS000G022082F04AtanDown ^ 2) 6 0 = q11EdgeS000G022082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge8 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (-2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082F04AtanH5_exact : hsum (-q11EdgeS000G022082F04AtanDown ^ 2) 5 1 = q11EdgeS000G022082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge8 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (-2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2473519553221009225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH6)) = q11EdgeS000G022082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F04AtanDown ^ 2) 5 0 q11EdgeS000G022082F04AtanH6 q11EdgeS000G022082F04AtanH5 q11EdgeS000G022082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3e32d1d6e078b327 : q11EdgeS000G022082F04AtanH4 = N3.frac (831114239309078568527471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanH4_exact : hsum (-q11EdgeS000G022082F04AtanDown ^ 2) 4 2 = q11EdgeS000G022082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge8 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (-2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F04AtanH4 = N3.frac (831114239309078568527471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3e32d1d6e078b327
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2473519553221009225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-2473519553221009225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH5) = N3.frac (-2473519553221009225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-2473519553221009225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831114239309078568527471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH5)) = N3.frac (831114239309078568527471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831114239309078568527471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831114239309078568527471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH5)) = q11EdgeS000G022082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F04AtanDown ^ 2) 4 1 q11EdgeS000G022082F04AtanH5 q11EdgeS000G022082F04AtanH4 q11EdgeS000G022082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d8de54fc3cba43b : q11EdgeS000G022082F04AtanH3 = N3.frac (565175695870306873022336169104517830206269223279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanH3_exact : hsum (-q11EdgeS000G022082F04AtanDown ^ 2) 3 3 = q11EdgeS000G022082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge8 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (-2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F04AtanH3 = N3.frac (565175695870306873022336169104517830206269223279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9d8de54fc3cba43b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F04AtanH4 = N3.frac (831114239309078568527471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3e32d1d6e078b327
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2473519553221009225 : Int) * (831114239309078568527471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-2055777321891410963582113926034828756919975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH4) = N3.frac (-2055777321891410963582113926034828756919975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-2055777321891410963582113926034828756919975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565175695870306873022336169104517830206269223279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH4)) = N3.frac (565175695870306873022336169104517830206269223279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565175695870306873022336169104517830206269223279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565175695870306873022336169104517830206269223279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH4)) = q11EdgeS000G022082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F04AtanDown ^ 2) 3 2 q11EdgeS000G022082F04AtanH4 q11EdgeS000G022082F04AtanH3 q11EdgeS000G022082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_411db468b4f43655 : q11EdgeS000G022082F04AtanH2 = N3.frac (298924898779692591571042542440160975012898279360246791178349504224563133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanH2_exact : hsum (-q11EdgeS000G022082F04AtanDown ^ 2) 2 4 = q11EdgeS000G022082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge8 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (-2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F04AtanH2 = N3.frac (298924898779692591571042542440160975012898279360246791178349504224563133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_411db468b4f43655
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F04AtanH3 = N3.frac (565175695870306873022336169104517830206269223279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9d8de54fc3cba43b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2473519553221009225 : Int) * (565175695870306873022336169104517830206269223279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-1397973134740494445064168942537979278075599376615298425465243748775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH3) = N3.frac (-1397973134740494445064168942537979278075599376615298425465243748775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-1397973134740494445064168942537979278075599376615298425465243748775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298924898779692591571042542440160975012898279360246791178349504224563133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH3)) = N3.frac (298924898779692591571042542440160975012898279360246791178349504224563133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298924898779692591571042542440160975012898279360246791178349504224563133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298924898779692591571042542440160975012898279360246791178349504224563133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH3)) = q11EdgeS000G022082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F04AtanDown ^ 2) 2 3 q11EdgeS000G022082F04AtanH3 q11EdgeS000G022082F04AtanH2 q11EdgeS000G022082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0cada12db0061e40 : q11EdgeS000G022082F04AtanH1 = N3.frac (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanH1_exact : hsum (-q11EdgeS000G022082F04AtanDown ^ 2) 1 5 = q11EdgeS000G022082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge8 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (-2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F04AtanH1 = N3.frac (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0cada12db0061e40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F04AtanH2 = N3.frac (298924898779692591571042542440160975012898279360246791178349504224563133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_411db468b4f43655
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2473519553221009225 : Int) * (298924898779692591571042542440160975012898279360246791178349504224563133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-147879316415236124958544004544385629781735581432094356522079409618875374613248894597580385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH2) = N3.frac (-147879316415236124958544004544385629781735581432094356522079409618875374613248894597580385) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-147879316415236124958544004544385629781735581432094356522079409618875374613248894597580385 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH2)) = N3.frac (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH2)) = q11EdgeS000G022082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F04AtanDown ^ 2) 1 4 q11EdgeS000G022082F04AtanH2 q11EdgeS000G022082F04AtanH1 q11EdgeS000G022082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a4b73837a7b7953e : q11EdgeS000G022082F04AtanH0 = N3.frac (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanH0_exact : hsum (-q11EdgeS000G022082F04AtanDown ^ 2) 0 6 = q11EdgeS000G022082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge8 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (-2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F04AtanH0 = N3.frac (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a4b73837a7b7953e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F04AtanH1 = N3.frac (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0cada12db0061e40
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2473519553221009225 : Int) * (7528737089215845338723216720356517297616445447407868287994653021404174408550679217159239121311 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-18622478401235619232072134448889459283510033720166500331989800637125527983776760432872730068173267633773625093975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH1) = N3.frac (-18622478401235619232072134448889459283510033720166500331989800637125527983776760432872730068173267633773625093975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-18622478401235619232072134448889459283510033720166500331989800637125527983776760432872730068173267633773625093975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH1)) = N3.frac (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F04AtanDown ^ 2)) * q11EdgeS000G022082F04AtanH1)) = q11EdgeS000G022082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F04AtanDown ^ 2) 0 5 q11EdgeS000G022082F04AtanH1 q11EdgeS000G022082F04AtanH0 q11EdgeS000G022082F04AtanH1_exact hBridge33
theorem q11EdgeS000G022082F04AtanP0_exact : (q11EdgeS000G022082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_21f5f73c3a28f842 : q11EdgeS000G022082F04AtanP1 = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanP1_exact : (q11EdgeS000G022082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G022082F04AtanP1 = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21f5f73c3a28f842
  have hBridge2 : q11EdgeS000G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge10 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2473519553221009225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04AtanP0 * (q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2473519553221009225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (2473519553221009225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F04AtanP0 * (q11EdgeS000G022082F04AtanDown ^ 2)) = q11EdgeS000G022082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04AtanDown ^ 2) 0 q11EdgeS000G022082F04AtanP0 q11EdgeS000G022082F04AtanP1 q11EdgeS000G022082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c17310eb1c149ed3 : q11EdgeS000G022082F04AtanP2 = N3.frac (6118298980166661087910597927535100625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanP2_exact : (q11EdgeS000G022082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G022082F04AtanP2 = N3.frac (6118298980166661087910597927535100625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c17310eb1c149ed3
  have hBridge2 : q11EdgeS000G022082F04AtanP1 = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21f5f73c3a28f842
  have hBridge3 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge10 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2473519553221009225 : Int) * (2473519553221009225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6118298980166661087910597927535100625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04AtanP1 * (q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (6118298980166661087910597927535100625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6118298980166661087910597927535100625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6118298980166661087910597927535100625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F04AtanP1 * (q11EdgeS000G022082F04AtanDown ^ 2)) = q11EdgeS000G022082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04AtanDown ^ 2) 1 q11EdgeS000G022082F04AtanP1 q11EdgeS000G022082F04AtanP2 q11EdgeS000G022082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_234c5c71d9e76c96 : q11EdgeS000G022082F04AtanP3 = N3.frac (15133732159894395915596040027556126607011159374428265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanP3_exact : (q11EdgeS000G022082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G022082F04AtanP3 = N3.frac (15133732159894395915596040027556126607011159374428265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_234c5c71d9e76c96
  have hBridge2 : q11EdgeS000G022082F04AtanP2 = N3.frac (6118298980166661087910597927535100625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c17310eb1c149ed3
  have hBridge3 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge10 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6118298980166661087910597927535100625 : Int) * (2473519553221009225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (15133732159894395915596040027556126607011159374428265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04AtanP2 * (q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (15133732159894395915596040027556126607011159374428265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15133732159894395915596040027556126607011159374428265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (15133732159894395915596040027556126607011159374428265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F04AtanP2 * (q11EdgeS000G022082F04AtanDown ^ 2)) = q11EdgeS000G022082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04AtanDown ^ 2) 2 q11EdgeS000G022082F04AtanP2 q11EdgeS000G022082F04AtanP3 q11EdgeS000G022082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70eaa15dbc1df3d9 : q11EdgeS000G022082F04AtanP4 = N3.frac (37433582410708405128365979180679784186944807787264979119009141428875390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanP4_exact : (q11EdgeS000G022082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G022082F04AtanP4 = N3.frac (37433582410708405128365979180679784186944807787264979119009141428875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_70eaa15dbc1df3d9
  have hBridge2 : q11EdgeS000G022082F04AtanP3 = N3.frac (15133732159894395915596040027556126607011159374428265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_234c5c71d9e76c96
  have hBridge3 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge10 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15133732159894395915596040027556126607011159374428265625 : Int) * (2473519553221009225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (37433582410708405128365979180679784186944807787264979119009141428875390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04AtanP3 * (q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (37433582410708405128365979180679784186944807787264979119009141428875390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37433582410708405128365979180679784186944807787264979119009141428875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (37433582410708405128365979180679784186944807787264979119009141428875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F04AtanP3 * (q11EdgeS000G022082F04AtanDown ^ 2)) = q11EdgeS000G022082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04AtanDown ^ 2) 3 q11EdgeS000G022082F04AtanP3 q11EdgeS000G022082F04AtanP4 q11EdgeS000G022082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1eec081d09711306 : q11EdgeS000G022082F04AtanP5 = N3.frac (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanP5_exact : (q11EdgeS000G022082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G022082F04AtanP5 = N3.frac (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1eec081d09711306
  have hBridge2 : q11EdgeS000G022082F04AtanP4 = N3.frac (37433582410708405128365979180679784186944807787264979119009141428875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_70eaa15dbc1df3d9
  have hBridge3 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge10 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37433582410708405128365979180679784186944807787264979119009141428875390625 : Int) * (2473519553221009225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04AtanP4 * (q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F04AtanP4 * (q11EdgeS000G022082F04AtanDown ^ 2)) = q11EdgeS000G022082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04AtanDown ^ 2) 4 q11EdgeS000G022082F04AtanP4 q11EdgeS000G022082F04AtanP5 q11EdgeS000G022082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9324de5d84df394b : q11EdgeS000G022082F04AtanP6 = N3.frac (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanP6_exact : (q11EdgeS000G022082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G022082F04AtanP6 = N3.frac (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9324de5d84df394b
  have hBridge2 : q11EdgeS000G022082F04AtanP5 = N3.frac (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1eec081d09711306
  have hBridge3 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1572742685 : Int) * (1572742685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2473519553221009225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F04AtanDown ^ 2) = (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanDown) := pow_two q11EdgeS000G022082F04AtanDown
  have hBridge10 : (q11EdgeS000G022082F04AtanDown ^ 2) = N3.frac (2473519553221009225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92592698039997283704023020761808556593316363469950517329843223214799030626561533328603515625 : Int) * (2473519553221009225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F04AtanP5 * (q11EdgeS000G022082F04AtanDown ^ 2)) = N3.frac (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F04AtanP5 * (q11EdgeS000G022082F04AtanDown ^ 2)) = q11EdgeS000G022082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F04AtanDown ^ 2) 5 q11EdgeS000G022082F04AtanP5 q11EdgeS000G022082F04AtanP6 q11EdgeS000G022082F04AtanP5_exact hBridge19
def q11EdgeS000G022082F04AtanSeries : QI := ⟨((2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Rat) / (9009 * 2 ^ 494)), ((2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G022082F04AtanShifted : QI := ⟨((2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Rat) / (9009 * 2 ^ 494)), ((2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G022082F04AtanPositive : QI := ⟨((68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G022082F04AtanValue : QI := ⟨((1720817924085 : Rat) / 1099511627776), ((1720817924087 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c5ef418f31ce4169 : q11EdgeS000G022082F04AtanSeries.lo = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8672616ef10aad2 : q11EdgeS000G022082F04AtanSeries.hi = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanSeries_exact : atser q11EdgeS000G022082F04AtanRatio = q11EdgeS000G022082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082F04AtanRatio q11EdgeS000G022082F04AtanDown q11EdgeS000G022082F04AtanUp q11EdgeS000G022082F04AtanH0 q11EdgeS000G022082F04AtanP6 q11EdgeS000G022082F04AtanSeries
    q11EdgeS000G022082F04AtanDown_exact q11EdgeS000G022082F04AtanUp_exact q11EdgeS000G022082F04AtanH0_exact q11EdgeS000G022082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F04AtanDown = N3.frac (1572742685) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G022082F04AtanUp = N3.frac (6290970741) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082F04AtanH0 = N3.frac (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a4b73837a7b7953e
  have hBridge7 : q11EdgeS000G022082F04AtanP6 = N3.frac (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9324de5d84df394b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1572742685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1572742685 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1572742685 : Int) * (1706580770902934645262603852203021383473232697118314492305178468270755698699989157846447534434634735424803301205069993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (2684012423799251308369830112605123015756106617695649697302458223592335624552471957582310713018357390786269759534125516403751205 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanH0) = N3.frac (2684012423799251308369830112605123015756106617695649697302458223592335624552471957582310713018357390786269759534125516403751205) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1572742685 : Int) * (229029849087421897743268025289989677577001312848835022228144637669766641354450536135489598978744848945556640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (360205019798896715184542794769226269134737339018401791981126880017100930847230572901419435687404431660554169796142578125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanP6) = N3.frac (360205019798896715184542794769226269134737339018401791981126880017100930847230572901419435687404431660554169796142578125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (360205019798896715184542794769226269134737339018401791981126880017100930847230572901419435687404431660554169796142578125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (360205019798896715184542794769226269134737339018401791981126880017100930847230572901419435687404431660554169796142578125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanP6) / (13 : Rat)) = N3.frac (360205019798896715184542794769226269134737339018401791981126880017100930847230572901419435687404431660554169796142578125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((2684012423799251308369830112605123015756106617695649697302458223592335624552471957582310713018357390786269759534125516403751205 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (360205019798896715184542794769226269134737339018401791981126880017100930847230572901419435687404431660554169796142578125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanH0) - ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanP6) / (13 : Rat))) = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((2684012423799251308369830112605123015756106617695649697302458223592335624552471957582310713018357390786269759534125516403751205 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (360205019798896715184542794769226269134737339018401791981126880017100930847230572901419435687404431660554169796142578125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (2636377184429102822905173725896765962336606918740277753417107062689128143413057851675451065026149577496632886967882879561836052577483814727081247406065 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanH0) + ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanP6) / (13 : Rat))) = N3.frac (2636377184429102822905173725896765962336606918740277753417107062689128143413057851675451065026149577496632886967882879561836052577483814727081247406065) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6290970741 : Int) * 274877906944 - (1572742685 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G022082F04AtanUp - q11EdgeS000G022082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2636377184429102822905173725896765962336606918740277753417107062689128143413057851675451065026149577496632886967882879561836052577483814727081247406065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanH0) + ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F04AtanUp - q11EdgeS000G022082F04AtanDown)) = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082F04AtanSeries.lo = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c5ef418f31ce4169
  have hBridge52 : q11EdgeS000G022082F04AtanSeries.hi = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8672616ef10aad2
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanH0) - ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanP6) / (13 : Rat))) = q11EdgeS000G022082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanH0) + ((q11EdgeS000G022082F04AtanDown * q11EdgeS000G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F04AtanUp - q11EdgeS000G022082F04AtanDown)) = q11EdgeS000G022082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4dfd8c545f2a11c8 : q11EdgeS000G022082F04AtanShifted.lo = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9831a7f98b7bdff : q11EdgeS000G022082F04AtanShifted.hi = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanShifted_exact : atanS q11EdgeS000G022082F04AtanReduced = q11EdgeS000G022082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082F04AtanReduced q11EdgeS000G022082F04AtanRatio q11EdgeS000G022082F04AtanIndex q11EdgeS000G022082F04AtanSeries q11EdgeS000G022082F04AtanShifted
    q11EdgeS000G022082F04AtanIndex_exact q11EdgeS000G022082F04AtanRatio_exact q11EdgeS000G022082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F04AtanSeries.lo = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c5ef418f31ce4169
  have hBridge5 : q11EdgeS000G022082F04AtanSeries.hi = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8672616ef10aad2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082F04AtanSeries.lo) = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082F04AtanSeries.hi) = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082F04AtanShifted.lo = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4dfd8c545f2a11c8
  have hBridge17 : q11EdgeS000G022082F04AtanShifted.hi = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9831a7f98b7bdff
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082F04AtanSeries.lo) = q11EdgeS000G022082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082F04AtanSeries.hi) = q11EdgeS000G022082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_19f424ea437cc1e0 : q11EdgeS000G022082F04AtanPositive.lo = N3.frac (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d3a9508c4978fb5 : q11EdgeS000G022082F04AtanPositive.hi = N3.frac (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F04AtanPositive_exact : atanP q11EdgeS000G022082F04AtanMagnitude = q11EdgeS000G022082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082F04AtanMagnitude q11EdgeS000G022082F04AtanReduced q11EdgeS000G022082F04AtanShifted q11EdgeS000G022082F04AtanPositive
    q11EdgeS000G022082F04AtanReduced_exact q11EdgeS000G022082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F04AtanMagnitude = N3.frac (34538478439386473249741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (1 : Int) * 197615515650000000000 < (34538478439386473249741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34340862923736473249740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082F04AtanShifted.lo = N3.frac (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4dfd8c545f2a11c8
  have hBridge24 : q11EdgeS000G022082F04AtanShifted.hi = N3.frac (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9831a7f98b7bdff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (2636377184848180587204637564422132886193441021139762874596758160613988636495834129858721586065871508752971828544645091219490580385689461195701371303921 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F04AtanShifted.hi) = N3.frac (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (2636377184429102822905173725397521804895336071494501439866959453668382191533552967989609209322447687342371312926515541699093510295955735389627634124815 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F04AtanShifted.lo) = N3.frac (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082F04AtanPositive.lo = N3.frac (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19f424ea437cc1e0
  have hBridge46 : q11EdgeS000G022082F04AtanPositive.hi = N3.frac (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d3a9508c4978fb5
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F04AtanShifted.hi) = q11EdgeS000G022082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F04AtanShifted.lo) = q11EdgeS000G022082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082F04AtanValue_exact : atanI q11EdgeS000G022082F04AtanArgument = q11EdgeS000G022082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082F04AtanArgument q11EdgeS000G022082F04AtanMagnitude q11EdgeS000G022082F04AtanPositive q11EdgeS000G022082F04AtanValue
    q11EdgeS000G022082F04AtanMagnitude_exact q11EdgeS000G022082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F04AtanArgument = N3.frac (34538478439386473249741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (0 : Int) * 197615515650000000000 ≤ (34538478439386473249741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34538478439386473249741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F04AtanPositive.lo = N3.frac (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19f424ea437cc1e0
  have hBridge10 : q11EdgeS000G022082F04AtanPositive.hi = N3.frac (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d3a9508c4978fb5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720817924085 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5878483224161108060489337959615646979438504443584659112352320319184104074468886773797201792009056392557401586566621332729581526028753385924696943771384978296052645888 rfl
  have hInt13 : (68774845923618540618367255406987339867863782349990171628894466357031373732736214877525350025134621450920646570576502238187806358597844936397198820402888870666876196063 : Int) * 1099511627776 < ((1720817924085 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38065005353646351334068176795394720596325746599022723853413531320292417792761220213177544586895629807722099698547054082372122869119228117707128361828615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G022082F04AtanPositive.lo) = N3.frac (1720817924085) 1099511627776 := root129_rdn_cert (1720817924085 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720817924087 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5878483465742991394544596663054231389270154344223830395439834922807605459024162036298862537064725923128747313361927755073245922246666846430350241066226466087675887615 rfl
  have hInt17 : (68774845923658506988625907923635895891309243811937874894493338300696712287595168910833846409413496578198907955403968016670015658359302531403126666984485292162086103841 : Int) * 1099511627776 ≤ (1720817924087 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38065005112064468000012918091956136186494096698383552570326016716668916408205944950675883841839960277150753971751747660028458472901314657201475064533773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G022082F04AtanPositive.hi) = N3.frac (1720817924087) 1099511627776 := root129_rup_cert (1720817924087 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082F04AtanValue.lo = N3.frac (1720817924085) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082F04AtanValue.hi = N3.frac (1720817924087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720817924085 : Int) * 1099511627776 = (1720817924085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082F04AtanPositive.lo) = q11EdgeS000G022082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720817924087 : Int) * 1099511627776 = (1720817924087 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082F04AtanPositive.hi) = q11EdgeS000G022082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082F04 : EV := ⟨⟨((7147202172115 : Rat) / 1099511627776), ((7147202172337 : Rat) / 1099511627776)⟩, ⟨((531161600747 : Rat) / 274877906944), ((531161600755 : Rat) / 274877906944)⟩, ⟨((1720817924085 : Rat) / 1099511627776), ((1720817924087 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082F04AtU_exact : edge q11EdgeS000G022082F04U q11EdgeS000G022082Y = q11EdgeS000G022082F04 := by
  refine q11Edge082_exact q11EdgeS000G022082F04U q11EdgeS000G022082Y q11EdgeS000G022082F04LogArgument q11EdgeS000G022082F04AtanArgument q11EdgeS000G022082F04LogValue q11EdgeS000G022082F04AtanValue q11EdgeS000G022082F04
    q11EdgeS000G022082F04LogArgument_exact q11EdgeS000G022082F04AtanArgument_exact q11EdgeS000G022082F04LogValue_exact q11EdgeS000G022082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F04U = N3.frac (34538478439386473249741) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (34538478439386473249741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34538478439386473249741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082F04LogValue.lo = N3.frac (531161600747) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G022082F04LogValue.hi = N3.frac (531161600755) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (531161600747 : Int) * (274877906944 : Int) = (531161600747 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.lo) = N3.frac (531161600747) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (531161600755 : Int) * (274877906944 : Int) = (531161600755 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.hi) = N3.frac (531161600755) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082F04AtanValue.lo = N3.frac (1720817924085) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082F04AtanValue.hi = N3.frac (1720817924087) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((531161600747 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256283693803 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.lo) - (1 : Rat)) = N3.frac (256283693803) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34538478439386473249741 : Int) * (256283693803 : Int) * (1374798928222877681363430932480000 : Int) = (8851648832781240205516672793055023 : Int) * 5001489364887230045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.lo) - (1 : Rat))) = N3.frac (8851648832781240205516672793055023) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1720817924085 : Int) * (8592493301392985508521443328 : Int) = (531344252199718483484765625 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.lo) = N3.frac (531344252199718483484765625) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8851648832781240205516672793055023 : Int) * 8592493301392985508521443328 + (531344252199718483484765625 : Int) * 1374798928222877681363430932480000) * (1374798928222877681363430932480000 : Int) = (8936663913133195162874235293055023 : Int) * 1374798928222877681363430932480000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.lo)) = N3.frac (8936663913133195162874235293055023) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((531161600755 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256283693811 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.hi) - (1 : Rat)) = N3.frac (256283693811) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34538478439386473249741 : Int) * (256283693811 : Int) * (1374798928222877681363430932480000 : Int) = (8851648833057548033031764579052951 : Int) * 5001489364887230045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.hi) - (1 : Rat))) = N3.frac (8851648833057548033031764579052951) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1720817924087 : Int) * (8592493301392985508521443328 : Int) = (531344252200336031971171875 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.hi) = N3.frac (531344252200336031971171875) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8851648833057548033031764579052951 : Int) * 8592493301392985508521443328 + (531344252200336031971171875 : Int) * 1374798928222877681363430932480000) * (1374798928222877681363430932480000 : Int) = (8936663913409601798147152079052951 : Int) * 1374798928222877681363430932480000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.hi)) = N3.frac (8936663913409601798147152079052951) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374798928222877681363430932480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7147202172115 : Int) * 1374798928222877681363430932480000 ≤ (8936663913133195162874235293055023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191936755071474488320822867918848 rfl
  have hInt80 : (8936663913133195162874235293055023 : Int) * 1099511627776 < ((7147202172115 : Int)+1) * 1374798928222877681363430932480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182862173151403193042608064561151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.lo))) = N3.frac (7147202172115) 1099511627776 := root129_rdn_cert (7147202172115 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374798928222877681363430932480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7147202172337 : Int)-1) * 1374798928222877681363430932480000 < (8936663913409601798147152079052951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273683094827380286978646633086975 rfl
  have hInt84 : (8936663913409601798147152079052951 : Int) * 1099511627776 ≤ (7147202172337 : Int) * 1374798928222877681363430932480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1101115833395497394384784299393024 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.hi))) = N3.frac (7147202172337) 1099511627776 := root129_rup_cert (7147202172337 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082F04.g.lo = N3.frac (7147202172115) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7147202172115 : Int) * 1099511627776 = (7147202172115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.lo))) = q11EdgeS000G022082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082F04.g.hi = N3.frac (7147202172337) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7147202172337 : Int) * 1099511627776 = (7147202172337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F04AtanValue.hi))) = q11EdgeS000G022082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082F04.l.lo = N3.frac (531161600747) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (531161600747 : Int) * 274877906944 = (531161600747 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.lo) = q11EdgeS000G022082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082F04.l.hi = N3.frac (531161600755) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (531161600755 : Int) * 274877906944 = (531161600755 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F04LogValue.hi) = q11EdgeS000G022082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082F04.a.lo = N3.frac (1720817924085) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720817924085 : Int) * 1099511627776 = (1720817924085 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082F04AtanValue.lo = q11EdgeS000G022082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082F04.a.hi = N3.frac (1720817924087) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720817924087 : Int) * 1099511627776 = (1720817924087 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082F04AtanValue.hi = q11EdgeS000G022082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082F04_exact : edge (q11EdgeS000G022082X + frequencyEdge 4) q11EdgeS000G022082Y = q11EdgeS000G022082F04 := by
  rw [q11EdgeS000G022082F04U_exact]
  exact q11EdgeS000G022082F04AtU_exact

end Li2Lean.P0.Q11Data
end
