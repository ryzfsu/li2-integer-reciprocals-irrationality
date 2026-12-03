/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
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
def q11EdgeS001G019082P05U : Rat := ((238947173686114097797 : Rat) / 156575864527785702500)
def q11EdgeS001G019082P05LogArgument : Rat := ((57362762151669634156368973457791280253209 : Rat) / 24516001352623501030126667763418506250000)
def q11EdgeS001G019082P05AtanArgument : Rat := ((238947173686114097797 : Rat) / 16340451006250000000)
theorem q11EdgeS001G019082P05U_exact : q11EdgeS001G019082X - pinnedEdge 5 = q11EdgeS001G019082P05U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (28 : Int) * 313151729055571405000) * (156575864527785702500 : Int) = (238947173686114097797 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 5) = N3.frac (238947173686114097797) (156575864527785702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P05U = N3.frac (238947173686114097797) (156575864527785702500) := rfl
  have hInt9 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238947173686114097797 : Int) * 156575864527785702500 = (238947173686114097797 : Int) * 156575864527785702500 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 5) = q11EdgeS001G019082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P05LogArgument_exact : q11EdgeS001G019082P05U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P05LogArgument := by
  have hBridge1 : q11EdgeS001G019082P05U = N3.frac (238947173686114097797) (156575864527785702500) := rfl
  have hInt2 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238947173686114097797 : Int) * (238947173686114097797 : Int) * (24516001352623501030126667763418506250000 : Int) = (57095751812581977518829910957791280253209 : Int) * 156575864527785702500 * 156575864527785702500 := rfl
  have hBridge6 : (q11EdgeS001G019082P05U * q11EdgeS001G019082P05U) = N3.frac (57095751812581977518829910957791280253209) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05U ^ 2) = (q11EdgeS001G019082P05U * q11EdgeS001G019082P05U) := pow_two q11EdgeS001G019082P05U
  have hBridge8 : (q11EdgeS001G019082P05U ^ 2) = N3.frac (57095751812581977518829910957791280253209) (24516001352623501030126667763418506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57095751812581977518829910957791280253209 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 24516001352623501030126667763418506250000) * (24516001352623501030126667763418506250000 : Int) = (57362762151669634156368973457791280253209 : Int) * 24516001352623501030126667763418506250000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P05U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (57362762151669634156368973457791280253209) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P05LogArgument = N3.frac (57362762151669634156368973457791280253209) (24516001352623501030126667763418506250000) := rfl
  have hInt23 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57362762151669634156368973457791280253209 : Int) * 24516001352623501030126667763418506250000 = (57362762151669634156368973457791280253209 : Int) * 24516001352623501030126667763418506250000 := rfl
  have hBridge26 : ((q11EdgeS001G019082P05U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P05AtanArgument_exact : q11EdgeS001G019082P05U / q11EdgeS001G019082Y = q11EdgeS001G019082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P05U = N3.frac (238947173686114097797) (156575864527785702500) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16340451006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238947173686114097797 : Int) * 62630345811114281 * (16340451006250000000 : Int) = (238947173686114097797 : Int) * 156575864527785702500 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P05U / q11EdgeS001G019082Y) = N3.frac (238947173686114097797) (16340451006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P05AtanArgument = N3.frac (238947173686114097797) (16340451006250000000) := rfl
  have hInt10 : (16340451006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16340451006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238947173686114097797 : Int) * 16340451006250000000 = (238947173686114097797 : Int) * 16340451006250000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P05U / q11EdgeS001G019082Y) = q11EdgeS001G019082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P05LogK : Int := 1
def q11EdgeS001G019082P05LogDown : Rat := ((1286323635733 : Rat) / 1099511627776)
def q11EdgeS001G019082P05LogUp : Rat := ((643161817867 : Rat) / 549755813888)
def q11EdgeS001G019082P05LogY : Rat := ((186812007957 : Rat) / 2385835263509)
theorem q11EdgeS001G019082P05LogK_exact : logRed q11EdgeS001G019082P05LogArgument = q11EdgeS001G019082P05LogK := by
  have hBridge1 : q11EdgeS001G019082P05LogArgument = N3.frac (57362762151669634156368973457791280253209) (24516001352623501030126667763418506250000) := rfl
  have hInt2 : (24516001352623501030126667763418506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11471906688810976282006351105504716621689 : Int) * 57362762151669634156368973457791280253209 + (-26842071239565818692231545913980424953357 : Int) * 24516001352623501030126667763418506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P05LogArgument.num = (57362762151669634156368973457791280253209 : Int) ∧ q11EdgeS001G019082P05LogArgument.den = (24516001352623501030126667763418506250000 : Nat) := N3.canonical hInt2 (11471906688810976282006351105504716621689) (-26842071239565818692231545913980424953357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57362762151669634156368973457791280253209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57362762151669634156368973457791280253209 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57362762151669634156368973457791280253209 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24516001352623501030126667763418506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24516001352623501030126667763418506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24516001352623501030126667763418506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49032002705247002060253335526837012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57362762151669634156368973457791280253209 : Int) * 1 * (49032002705247002060253335526837012500000 : Int) = (57362762151669634156368973457791280253209 : Int) * 24516001352623501030126667763418506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P05LogArgument / pow2z (1 : Int)) = N3.frac (57362762151669634156368973457791280253209) (49032002705247002060253335526837012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49032002705247002060253335526837012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49032002705247002060253335526837012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57362762151669634156368973457791280253209 : Int) * 3 ≤ (4 : Int) * 49032002705247002060253335526837012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24039724365979105771906421733974209240373 rfl
  have hBridge42 : (q11EdgeS001G019082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49032002705247002060253335526837012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49032002705247002060253335526837012499999 rfl
  have hInt45 : (2 : Int) * 49032002705247002060253335526837012500000 ≤ (57362762151669634156368973457791280253209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74024281044514898348600249319699815759627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57362762151669634156368973457791280253209 : Int) - (Nat.log2 24516001352623501030126667763418506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G019082P05LogDown_exact : rdn (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK) = q11EdgeS001G019082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogArgument = N3.frac (57362762151669634156368973457791280253209) (24516001352623501030126667763418506250000) := rfl
  have hInt10 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49032002705247002060253335526837012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57362762151669634156368973457791280253209 : Int) * 1 * (49032002705247002060253335526837012500000 : Int) = (57362762151669634156368973457791280253209 : Int) * 24516001352623501030126667763418506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK) = N3.frac (57362762151669634156368973457791280253209) (49032002705247002060253335526837012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49032002705247002060253335526837012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286323635733 : Int) * 49032002705247002060253335526837012500000 ≤ (57362762151669634156368973457791280253209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26188401516046438316908868152865375033184 rfl
  have hInt18 : (57362762151669634156368973457791280253209 : Int) * 1099511627776 < ((1286323635733 : Int)+1) * 49032002705247002060253335526837012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22843601189200563743344467373971637466815 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK)) = N3.frac (1286323635733) 1099511627776 := root129_rdn_cert (1286323635733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P05LogDown = N3.frac (1286323635733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286323635733 : Int) * 1099511627776 = (1286323635733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK)) = q11EdgeS001G019082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P05LogUp_exact : rup (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK) = q11EdgeS001G019082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogArgument = N3.frac (57362762151669634156368973457791280253209) (24516001352623501030126667763418506250000) := rfl
  have hInt10 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49032002705247002060253335526837012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57362762151669634156368973457791280253209 : Int) * 1 * (49032002705247002060253335526837012500000 : Int) = (57362762151669634156368973457791280253209 : Int) * 24516001352623501030126667763418506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK) = N3.frac (57362762151669634156368973457791280253209) (49032002705247002060253335526837012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49032002705247002060253335526837012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286323635734 : Int)-1) * 49032002705247002060253335526837012500000 < (57362762151669634156368973457791280253209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26188401516046438316908868152865375033183 rfl
  have hInt18 : (57362762151669634156368973457791280253209 : Int) * 1099511627776 ≤ (1286323635734 : Int) * 49032002705247002060253335526837012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22843601189200563743344467373971637466816 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK)) = N3.frac (1286323635734) 1099511627776 := root129_rup_cert (1286323635734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P05LogUp = N3.frac (643161817867) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286323635734 : Int) * 549755813888 = (643161817867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P05LogArgument / pow2z q11EdgeS001G019082P05LogK)) = q11EdgeS001G019082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P05LogY_exact : logCoordinate q11EdgeS001G019082P05LogDown = q11EdgeS001G019082P05LogY := by
  have hBridge1 : q11EdgeS001G019082P05LogDown = N3.frac (1286323635733) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1286323635733 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186812007957 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P05LogDown - (1 : Rat)) = N3.frac (186812007957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1286323635733 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385835263509 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P05LogDown + (1 : Rat)) = N3.frac (2385835263509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186812007957 : Int) * 1099511627776 * (2385835263509 : Int) = (186812007957 : Int) * 1099511627776 * (2385835263509 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P05LogDown - (1 : Rat)) / (q11EdgeS001G019082P05LogDown + (1 : Rat))) = N3.frac (186812007957) (2385835263509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P05LogDown = ((q11EdgeS001G019082P05LogDown - (1 : Rat)) / (q11EdgeS001G019082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P05LogDown = N3.frac (186812007957) (2385835263509) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt23 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186812007957 : Int) * 2385835263509 = (186812007957 : Int) * 2385835263509 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P05LogDown = q11EdgeS001G019082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P05LogH0 : Rat := ((2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572 : Rat) / 2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385)
def q11EdgeS001G019082P05LogH1 : Rat := ((405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089 : Rat) / 1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755)
def q11EdgeS001G019082P05LogH2 : Rat := ((14263964710262130027019896104366791138364615425209733236989041069907108232032 : Rat) / 71007373611189137247307493133369404049128342527403794786243195543136338919785)
def q11EdgeS001G019082P05LogH3 : Rat := ((358121883628711735271227002344291298950158087280135 : Rat) / 2494896527050710194550725837718038875311369044187197)
def q11EdgeS001G019082P05LogH4 : Rat := ((62928397487485990218748532 : Rat) / 563528780555702887232315019)
def q11EdgeS001G019082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P05LogP1 : Rat := ((34898726316926231313849 : Rat) / 5692209904603059466993081)
def q11EdgeS001G019082P05LogP2 : Rat := ((1217921098543719518111508607547322444739194801 : Rat) / 32401253598061171357801634256078426952095701872561)
def q11EdgeS001G019082P05LogP3 : Rat := ((42503895093687410282509510794500025786413222343741914214676580099049 : Rat) / 184434736652439317525474008138621828699034655915334531912319988423730750441)
def q11EdgeS001G019082P05LogP4 : Rat := ((1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601 : Rat) / 1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721)
def q11EdgeS001G019082P05LogP5 : Rat := ((51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249 : Rat) / 5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401)
def q11EdgeS001G019082P05LogP6 : Rat := ((1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401 : Rat) / 34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481)
theorem q11EdgeS001G019082P05LogH6_exact : hsum (q11EdgeS001G019082P05LogY ^ 2) 6 0 = q11EdgeS001G019082P05LogH6 := by
  have hBridge1 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt2 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge6 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge8 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P05LogH5_exact : hsum (q11EdgeS001G019082P05LogY ^ 2) 5 1 = q11EdgeS001G019082P05LogH5 := by
  have hBridge1 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt2 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge6 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge8 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34898726316926231313849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5692209904603059466993081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH6)) = q11EdgeS001G019082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 5 0 q11EdgeS001G019082P05LogH6 q11EdgeS001G019082P05LogH5 q11EdgeS001G019082P05LogH6_exact hBridge32
theorem q11EdgeS001G019082P05LogH4_exact : hsum (q11EdgeS001G019082P05LogY ^ 2) 4 2 = q11EdgeS001G019082P05LogH4 := by
  have hBridge1 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt2 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge6 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge8 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogH4 = N3.frac (62928397487485990218748532) (563528780555702887232315019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62614308950633654136923891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34898726316926231313849 : Int) * (1 : Int) * (62614308950633654136923891 : Int) = (34898726316926231313849 : Int) * 5692209904603059466993081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH5) = N3.frac (34898726316926231313849) (62614308950633654136923891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62614308950633654136923891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563528780555702887232315019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62614308950633654136923891 + (34898726316926231313849 : Int) * 9) * (563528780555702887232315019 : Int) = (62928397487485990218748532 : Int) * 9 * 62614308950633654136923891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH5)) = N3.frac (62928397487485990218748532) (563528780555702887232315019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563528780555702887232315019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563528780555702887232315019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62928397487485990218748532 : Int) * 563528780555702887232315019 = (62928397487485990218748532 : Int) * 563528780555702887232315019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH5)) = q11EdgeS001G019082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 4 1 q11EdgeS001G019082P05LogH5 q11EdgeS001G019082P05LogH4 q11EdgeS001G019082P05LogH5_exact hBridge32
theorem q11EdgeS001G019082P05LogH3_exact : hsum (q11EdgeS001G019082P05LogY ^ 2) 3 3 = q11EdgeS001G019082P05LogH3 := by
  have hBridge1 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt2 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge6 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge8 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogH3 = N3.frac (358121883628711735271227002344291298950158087280135) (2494896527050710194550725837718038875311369044187197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P05LogH4 = N3.frac (62928397487485990218748532) (563528780555702887232315019) := rfl
  have hInt19 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563528780555702887232315019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356413789578672884935817976816862696473052720598171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34898726316926231313849 : Int) * (62928397487485990218748532 : Int) * (356413789578672884935817976816862696473052720598171 : Int) = (244013435719835762201289361061228925300766668852 : Int) * 5692209904603059466993081 * 563528780555702887232315019 := rfl
  have hBridge23 : ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH4) = N3.frac (244013435719835762201289361061228925300766668852) (356413789578672884935817976816862696473052720598171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356413789578672884935817976816862696473052720598171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2494896527050710194550725837718038875311369044187197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356413789578672884935817976816862696473052720598171 + (244013435719835762201289361061228925300766668852 : Int) * 7) * (2494896527050710194550725837718038875311369044187197 : Int) = (358121883628711735271227002344291298950158087280135 : Int) * 7 * 356413789578672884935817976816862696473052720598171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH4)) = N3.frac (358121883628711735271227002344291298950158087280135) (2494896527050710194550725837718038875311369044187197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2494896527050710194550725837718038875311369044187197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2494896527050710194550725837718038875311369044187197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358121883628711735271227002344291298950158087280135 : Int) * 2494896527050710194550725837718038875311369044187197 = (358121883628711735271227002344291298950158087280135 : Int) * 2494896527050710194550725837718038875311369044187197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH4)) = q11EdgeS001G019082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 3 2 q11EdgeS001G019082P05LogH4 q11EdgeS001G019082P05LogH3 q11EdgeS001G019082P05LogH4_exact hBridge32
theorem q11EdgeS001G019082P05LogH2_exact : hsum (q11EdgeS001G019082P05LogY ^ 2) 2 4 = q11EdgeS001G019082P05LogH2 := by
  have hBridge1 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt2 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge6 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge8 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogH2 = N3.frac (14263964710262130027019896104366791138364615425209733236989041069907108232032) (71007373611189137247307493133369404049128342527403794786243195543136338919785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P05LogH3 = N3.frac (358121883628711735271227002344291298950158087280135) (2494896527050710194550725837718038875311369044187197) := rfl
  have hInt19 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2494896527050710194550725837718038875311369044187197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14201474722237827449461498626673880809825668505480758957248639108627267783957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34898726316926231313849 : Int) * (358121883628711735271227002344291298950158087280135 : Int) * (14201474722237827449461498626673880809825668505480758957248639108627267783957 : Int) = (12497997604860515511679495538582065707789383945794855948080392255968089615 : Int) * 5692209904603059466993081 * 2494896527050710194550725837718038875311369044187197 := rfl
  have hBridge23 : ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH3) = N3.frac (12497997604860515511679495538582065707789383945794855948080392255968089615) (14201474722237827449461498626673880809825668505480758957248639108627267783957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14201474722237827449461498626673880809825668505480758957248639108627267783957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71007373611189137247307493133369404049128342527403794786243195543136338919785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14201474722237827449461498626673880809825668505480758957248639108627267783957 + (12497997604860515511679495538582065707789383945794855948080392255968089615 : Int) * 5) * (71007373611189137247307493133369404049128342527403794786243195543136338919785 : Int) = (14263964710262130027019896104366791138364615425209733236989041069907108232032 : Int) * 5 * 14201474722237827449461498626673880809825668505480758957248639108627267783957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH3)) = N3.frac (14263964710262130027019896104366791138364615425209733236989041069907108232032) (71007373611189137247307493133369404049128342527403794786243195543136338919785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71007373611189137247307493133369404049128342527403794786243195543136338919785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71007373611189137247307493133369404049128342527403794786243195543136338919785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14263964710262130027019896104366791138364615425209733236989041069907108232032 : Int) * 71007373611189137247307493133369404049128342527403794786243195543136338919785 = (14263964710262130027019896104366791138364615425209733236989041069907108232032 : Int) * 71007373611189137247307493133369404049128342527403794786243195543136338919785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH3)) = q11EdgeS001G019082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 2 3 q11EdgeS001G019082P05LogH3 q11EdgeS001G019082P05LogH2 q11EdgeS001G019082P05LogH3_exact hBridge32
theorem q11EdgeS001G019082P05LogH1_exact : hsum (q11EdgeS001G019082P05LogY ^ 2) 1 5 = q11EdgeS001G019082P05LogH1 := by
  have hBridge1 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt2 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge6 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge8 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogH1 = N3.frac (405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089) (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P05LogH2 = N3.frac (14263964710262130027019896104366791138364615425209733236989041069907108232032) (71007373611189137247307493133369404049128342527403794786243195543136338919785) := rfl
  have hInt19 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71007373611189137247307493133369404049128342527403794786243195543136338919785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (404188875369460721138881296073712600972527846076577469241990726998871421201995397937973937525609007585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34898726316926231313849 : Int) * (14263964710262130027019896104366791138364615425209733236989041069907108232032 : Int) * (404188875369460721138881296073712600972527846076577469241990726998871421201995397937973937525609007585 : Int) = (497794200617732043206454902541167128655731931325278075231552935202451156927670074068251242907011168 : Int) * 5692209904603059466993081 * 71007373611189137247307493133369404049128342527403794786243195543136338919785 := rfl
  have hBridge23 : ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH2) = N3.frac (497794200617732043206454902541167128655731931325278075231552935202451156927670074068251242907011168) (404188875369460721138881296073712600972527846076577469241990726998871421201995397937973937525609007585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404188875369460721138881296073712600972527846076577469241990726998871421201995397937973937525609007585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 404188875369460721138881296073712600972527846076577469241990726998871421201995397937973937525609007585 + (497794200617732043206454902541167128655731931325278075231552935202451156927670074068251242907011168 : Int) * 3) * (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 : Int) = (405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089 : Int) * 3 * 404188875369460721138881296073712600972527846076577469241990726998871421201995397937973937525609007585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH2)) = N3.frac (405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089) (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089 : Int) * 1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 = (405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089 : Int) * 1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH2)) = q11EdgeS001G019082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 1 4 q11EdgeS001G019082P05LogH2 q11EdgeS001G019082P05LogH1 q11EdgeS001G019082P05LogH2_exact hBridge32
theorem q11EdgeS001G019082P05LogH0_exact : hsum (q11EdgeS001G019082P05LogY ^ 2) 0 6 = q11EdgeS001G019082P05LogH0 := by
  have hBridge1 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt2 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge6 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge8 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P05LogH0 = N3.frac (2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572) (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P05LogH1 = N3.frac (405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089) (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755) := rfl
  have hInt19 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34898726316926231313849 : Int) * (405682257971313917268500660781336102358495041870553303467685385804478774672778408160178691254330041089 : Int) * (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) = (4719264697524516462827089963739141871119034062956188682482186960679612562314994983663339468595122648648385679297378208247187 : Int) * 5692209904603059466993081 * 1212566626108382163416643888221137802917583538229732407725972180996614263605986193813921812576827022755 := rfl
  have hBridge23 : ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH1) = N3.frac (4719264697524516462827089963739141871119034062956188682482186960679612562314994983663339468595122648648385679297378208247187) (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 + (4719264697524516462827089963739141871119034062956188682482186960679612562314994983663339468595122648648385679297378208247187 : Int) * 1) * (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) = (2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572 : Int) * 1 * 2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH1)) = N3.frac (2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572) (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572 : Int) * 2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 = (2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572 : Int) * 2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P05LogY ^ 2) * q11EdgeS001G019082P05LogH1)) = q11EdgeS001G019082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 0 5 q11EdgeS001G019082P05LogH1 q11EdgeS001G019082P05LogH0 q11EdgeS001G019082P05LogH1_exact hBridge32
theorem q11EdgeS001G019082P05LogP0_exact : (q11EdgeS001G019082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P05LogP0 := by
  have hBridge1 : q11EdgeS001G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P05LogP1_exact : (q11EdgeS001G019082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P05LogP1 := by
  have hBridge1 : q11EdgeS001G019082P05LogP1 = N3.frac (34898726316926231313849) (5692209904603059466993081) := rfl
  have hBridge2 : q11EdgeS001G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt4 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge8 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge10 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34898726316926231313849 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 1 * 5692209904603059466993081 := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogP0 * (q11EdgeS001G019082P05LogY ^ 2)) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34898726316926231313849 : Int) * 5692209904603059466993081 = (34898726316926231313849 : Int) * 5692209904603059466993081 := rfl
  have hBridge19 : (q11EdgeS001G019082P05LogP0 * (q11EdgeS001G019082P05LogY ^ 2)) = q11EdgeS001G019082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 0 q11EdgeS001G019082P05LogP0 q11EdgeS001G019082P05LogP1 q11EdgeS001G019082P05LogP0_exact hBridge19
theorem q11EdgeS001G019082P05LogP2_exact : (q11EdgeS001G019082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P05LogP2 := by
  have hBridge1 : q11EdgeS001G019082P05LogP2 = N3.frac (1217921098543719518111508607547322444739194801) (32401253598061171357801634256078426952095701872561) := rfl
  have hBridge2 : q11EdgeS001G019082P05LogP1 = N3.frac (34898726316926231313849) (5692209904603059466993081) := rfl
  have hBridge3 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt4 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge8 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge10 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge9.trans hBridge8
  have hInt11 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32401253598061171357801634256078426952095701872561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34898726316926231313849 : Int) * (34898726316926231313849 : Int) * (32401253598061171357801634256078426952095701872561 : Int) = (1217921098543719518111508607547322444739194801 : Int) * 5692209904603059466993081 * 5692209904603059466993081 := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogP1 * (q11EdgeS001G019082P05LogY ^ 2)) = N3.frac (1217921098543719518111508607547322444739194801) (32401253598061171357801634256078426952095701872561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32401253598061171357801634256078426952095701872561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32401253598061171357801634256078426952095701872561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1217921098543719518111508607547322444739194801 : Int) * 32401253598061171357801634256078426952095701872561 = (1217921098543719518111508607547322444739194801 : Int) * 32401253598061171357801634256078426952095701872561 := rfl
  have hBridge19 : (q11EdgeS001G019082P05LogP1 * (q11EdgeS001G019082P05LogY ^ 2)) = q11EdgeS001G019082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 1 q11EdgeS001G019082P05LogP1 q11EdgeS001G019082P05LogP2 q11EdgeS001G019082P05LogP1_exact hBridge19
theorem q11EdgeS001G019082P05LogP3_exact : (q11EdgeS001G019082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P05LogP3 := by
  have hBridge1 : q11EdgeS001G019082P05LogP3 = N3.frac (42503895093687410282509510794500025786413222343741914214676580099049) (184434736652439317525474008138621828699034655915334531912319988423730750441) := rfl
  have hBridge2 : q11EdgeS001G019082P05LogP2 = N3.frac (1217921098543719518111508607547322444739194801) (32401253598061171357801634256078426952095701872561) := rfl
  have hBridge3 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt4 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge8 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge10 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge9.trans hBridge8
  have hInt11 : (32401253598061171357801634256078426952095701872561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184434736652439317525474008138621828699034655915334531912319988423730750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1217921098543719518111508607547322444739194801 : Int) * (34898726316926231313849 : Int) * (184434736652439317525474008138621828699034655915334531912319988423730750441 : Int) = (42503895093687410282509510794500025786413222343741914214676580099049 : Int) * 32401253598061171357801634256078426952095701872561 * 5692209904603059466993081 := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogP2 * (q11EdgeS001G019082P05LogY ^ 2)) = N3.frac (42503895093687410282509510794500025786413222343741914214676580099049) (184434736652439317525474008138621828699034655915334531912319988423730750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184434736652439317525474008138621828699034655915334531912319988423730750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184434736652439317525474008138621828699034655915334531912319988423730750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42503895093687410282509510794500025786413222343741914214676580099049 : Int) * 184434736652439317525474008138621828699034655915334531912319988423730750441 = (42503895093687410282509510794500025786413222343741914214676580099049 : Int) * 184434736652439317525474008138621828699034655915334531912319988423730750441 := rfl
  have hBridge19 : (q11EdgeS001G019082P05LogP2 * (q11EdgeS001G019082P05LogY ^ 2)) = q11EdgeS001G019082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 2 q11EdgeS001G019082P05LogP2 q11EdgeS001G019082P05LogP3 q11EdgeS001G019082P05LogP2_exact hBridge19
theorem q11EdgeS001G019082P05LogP4_exact : (q11EdgeS001G019082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P05LogP4 := by
  have hBridge1 : q11EdgeS001G019082P05LogP4 = N3.frac (1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601) (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721) := rfl
  have hBridge2 : q11EdgeS001G019082P05LogP3 = N3.frac (42503895093687410282509510794500025786413222343741914214676580099049) (184434736652439317525474008138621828699034655915334531912319988423730750441) := rfl
  have hBridge3 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt4 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge8 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge10 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge9.trans hBridge8
  have hInt11 : (184434736652439317525474008138621828699034655915334531912319988423730750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42503895093687410282509510794500025786413222343741914214676580099049 : Int) * (34898726316926231313849 : Int) * (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 : Int) = (1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601 : Int) * 184434736652439317525474008138621828699034655915334531912319988423730750441 * 5692209904603059466993081 := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogP3 * (q11EdgeS001G019082P05LogY ^ 2)) = N3.frac (1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601) (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601 : Int) * 1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 = (1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601 : Int) * 1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 := rfl
  have hBridge19 : (q11EdgeS001G019082P05LogP3 * (q11EdgeS001G019082P05LogY ^ 2)) = q11EdgeS001G019082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 3 q11EdgeS001G019082P05LogP3 q11EdgeS001G019082P05LogP4 q11EdgeS001G019082P05LogP3_exact hBridge19
theorem q11EdgeS001G019082P05LogP5_exact : (q11EdgeS001G019082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P05LogP5 := by
  have hBridge1 : q11EdgeS001G019082P05LogP5 = N3.frac (51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249) (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401) := rfl
  have hBridge2 : q11EdgeS001G019082P05LogP4 = N3.frac (1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601) (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721) := rfl
  have hBridge3 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt4 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge8 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge10 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge9.trans hBridge8
  have hInt11 : (1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1483331802277940549300429813856383214423005724585119037900617875637593360697236241825429601 : Int) * (34898726316926231313849 : Int) * (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 : Int) = (51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249 : Int) * 1049841234725872002958133236555097664863708691107993426602573316880185509615572462176555681884698721 * 5692209904603059466993081 := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogP4 * (q11EdgeS001G019082P05LogY ^ 2)) = N3.frac (51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249) (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249 : Int) * 5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 = (51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249 : Int) * 5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 := rfl
  have hBridge19 : (q11EdgeS001G019082P05LogP4 * (q11EdgeS001G019082P05LogY ^ 2)) = q11EdgeS001G019082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 4 q11EdgeS001G019082P05LogP4 q11EdgeS001G019082P05LogP5 q11EdgeS001G019082P05LogP4_exact hBridge19
theorem q11EdgeS001G019082P05LogP6_exact : (q11EdgeS001G019082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P05LogP6 := by
  have hBridge1 : q11EdgeS001G019082P05LogP6 = N3.frac (1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401) (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481) := rfl
  have hBridge2 : q11EdgeS001G019082P05LogP5 = N3.frac (51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249) (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401) := rfl
  have hBridge3 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hInt4 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge8 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge10 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge9.trans hBridge8
  have hInt11 : (5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51766390604890780958252307300989192194073428966487592428709017496082446817512221928117060377393186661433085844249 : Int) * (34898726316926231313849 : Int) * (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 : Int) = (1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401 : Int) * 5975916674567314035715745716181587714187910211737724986633727061084197617978572373341452149430596629279741161378881476549401 * 5692209904603059466993081 := rfl
  have hBridge15 : (q11EdgeS001G019082P05LogP5 * (q11EdgeS001G019082P05LogY ^ 2)) = N3.frac (1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401) (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401 : Int) * 34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 = (1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401 : Int) * 34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 := rfl
  have hBridge19 : (q11EdgeS001G019082P05LogP5 * (q11EdgeS001G019082P05LogY ^ 2)) = q11EdgeS001G019082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05LogY ^ 2) 5 q11EdgeS001G019082P05LogP5 q11EdgeS001G019082P05LogP6 q11EdgeS001G019082P05LogP5_exact hBridge19
def q11EdgeS001G019082P05LogPositive : QI := ⟨((233665277913 : Rat) / 274877906944), ((467330555827 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P05LogPositive_exact : logPos q11EdgeS001G019082P05LogArgument q11EdgeS001G019082P05LogK = q11EdgeS001G019082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P05LogArgument q11EdgeS001G019082P05LogK q11EdgeS001G019082P05LogDown q11EdgeS001G019082P05LogUp q11EdgeS001G019082P05LogY q11EdgeS001G019082P05LogH0 q11EdgeS001G019082P05LogP6 q11EdgeS001G019082P05LogPositive
    q11EdgeS001G019082P05LogDown_exact q11EdgeS001G019082P05LogUp_exact q11EdgeS001G019082P05LogY_exact q11EdgeS001G019082P05LogH0_exact q11EdgeS001G019082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P05LogDown = N3.frac (1286323635733) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P05LogUp = N3.frac (643161817867) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082P05LogY = N3.frac (186812007957) (2385835263509) := rfl
  have hBridge7 : q11EdgeS001G019082P05LogH0 = N3.frac (2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572) (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385) := rfl
  have hBridge8 : q11EdgeS001G019082P05LogP6 = N3.frac (1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401) (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1286323635733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286323635732 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2385835263509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385835263508 rfl
  have hInt15 : (0 : Int) * 2385835263509 ≤ (186812007957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186812007957 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G019082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186812007957 : Int) * (2305447184405940420213389190693650411833464465581980308536467105478095695484065358720122416999374824921348732810166746679766572 : Int) * (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 : Int) = (430685217757685788098971585129800011084809490703177658034131807933242771353976666759931568300501281857232481372904737251237356179366613404 : Int) * 2385835263509 * 2300727919708415903750562100729911269962345431519024119853984918517416082921750363736459077530779702272700347130869368471519385 := rfl
  have hBridge21 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0) = N3.frac (430685217757685788098971585129800011084809490703177658034131807933242771353976666759931568300501281857232481372904737251237356179366613404) (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (430685217757685788098971585129800011084809490703177658034131807933242771353976666759931568300501281857232481372904737251237356179366613404 : Int) * (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 : Int) = (861370435515371576197943170259600022169618981406355316068263615866485542707953333519863136601002563714464962745809474502474712358733226808 : Int) * 1 * 5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) = N3.frac (861370435515371576197943170259600022169618981406355316068263615866485542707953333519863136601002563714464962745809474502474712358733226808) (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81156982887727998863167890261643187924470101748535116561773029016699429427526336752570662607771740177052656832952823134764711242243114017942438393730930325993829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186812007957 : Int) * (1806581098135184707716740012064860160265123069292383031082080119723036891798294601980622129379187627688479566284859722595401154650704401 : Int) * (81156982887727998863167890261643187924470101748535116561773029016699429427526336752570662607771740177052656832952823134764711242243114017942438393730930325993829 : Int) = (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757 : Int) * 2385835263509 * 34016172084054642993339006984923431978440028141837864284084712221013186905449232023400185408300357493805629474680858437857766836675978285293021694481 := rfl
  have hBridge31 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) = N3.frac (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757) (81156982887727998863167890261643187924470101748535116561773029016699429427526336752570662607771740177052656832952823134764711242243114017942438393730930325993829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2385835263509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (186812007957 : Int) * (186812007957 : Int) * (5692209904603059466993081 : Int) = (34898726316926231313849 : Int) * 2385835263509 * 2385835263509 := rfl
  have hBridge36 : (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) = N3.frac (34898726316926231313849) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G019082P05LogY ^ 2) = (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogY) := pow_two q11EdgeS001G019082P05LogY
  have hBridge38 : (q11EdgeS001G019082P05LogY ^ 2) = N3.frac (34898726316926231313849) (5692209904603059466993081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5692209904603059466993081 - (34898726316926231313849 : Int) * 1) * (5692209904603059466993081 : Int) = (5657311178286133235679232 : Int) * 1 * 5692209904603059466993081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2)) = N3.frac (5657311178286133235679232) (5692209904603059466993081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81156982887727998863167890261643187924470101748535116561773029016699429427526336752570662607771740177052656832952823134764711242243114017942438393730930325993829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5692209904603059466993081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80659412456915892190113074939453869096202047815555354542170088896376357847719332955146846137785308299035256290802467117003239998401256462443386266510187758092288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5657311178286133235679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757 : Int) * 5692209904603059466993081 * (80659412456915892190113074939453869096202047815555354542170088896376357847719332955146846137785308299035256290802467117003239998401256462443386266510187758092288 : Int) = (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757 : Int) * 81156982887727998863167890261643187924470101748535116561773029016699429427526336752570662607771740177052656832952823134764711242243114017942438393730930325993829 * (5657311178286133235679232 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))) = N3.frac (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757) (80659412456915892190113074939453869096202047815555354542170088896376357847719332955146846137785308299035256290802467117003239998401256462443386266510187758092288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80659412456915892190113074939453869096202047815555354542170088896376357847719332955146846137785308299035256290802467117003239998401256462443386266510187758092288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757 : Int) * (40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 : Int) = (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757 : Int) * 1 * 80659412456915892190113074939453869096202047815555354542170088896376357847719332955146846137785308299035256290802467117003239998401256462443386266510187758092288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2)))) = N3.frac (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757) (40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G019082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G019082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G019082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G019082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((643161817867 : Int) * 1099511627776 - (1286323635733 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G019082P05LogUp - q11EdgeS001G019082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286323635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1286323635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1286323635733 : Int) = (1 : Int) * 1099511627776 * (1286323635733 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G019082P05LogUp - q11EdgeS001G019082P05LogDown) / q11EdgeS001G019082P05LogDown) = N3.frac (1) (1286323635733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((861370435515371576197943170259600022169618981406355316068263615866485542707953333519863136601002563714464962745809474502474712358733226808 : Int) * 40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 - (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757 : Int) * 5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965) * (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) = (2436520296743023325288917859918928193586467032582270841899686010933766680838813588566153203098035502047638182808162615665008490986581441395655918633130047731904283 : Int) * 5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 * 40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) = N3.frac (2436520296743023325288917859918928193586467032582270841899686010933766680838813588566153203098035502047638182808162615665008490986581441395655918633130047731904283) (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G019082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2436520296743023325288917859918928193586467032582270841899686010933766680838813588566153203098035502047638182808162615665008490986581441395655918633130047731904283 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440) * (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 : Int) = (1258752139119493706550576323291638719954863757326079888348439344271850904214671077284891484750192909433010721394807323887942240769669064484031708856627405509454064637909070190123 : Int) * 15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) + ((q11EdgeS001G019082P05LogK : Rat) * L2.lo)) = N3.frac (1258752139119493706550576323291638719954863757326079888348439344271850904214671077284891484750192909433010721394807323887942240769669064484031708856627405509454064637909070190123) (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((861370435515371576197943170259600022169618981406355316068263615866485542707953333519863136601002563714464962745809474502474712358733226808 : Int) * 40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 + (337491042479795923479644354435960932259540466050232921161997329645811480466827559224234129193395082573936198254039123426120893194214378115266918757 : Int) * 5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965) * (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) = (2436520296743283193391627302780007519739382722500110688058544690283061418782640863406112660318638162327117097021744546537664101111619554483415463704278803259347173 : Int) * 5489157802580041852169688711001816456008801249115873225138358906674711293803408873692691441071242852030016598873973491835503868473076621965 * 40329706228457946095056537469726934548101023907777677271085044448188178923859666477573423068892654149517628145401233558501619999200628231221693133255093879046144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) = N3.frac (2436520296743283193391627302780007519739382722500110688058544690283061418782640863406112660318638162327117097021744546537664101111619554483415463704278803259347173) (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286323635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2436520296743283193391627302780007519739382722500110688058544690283061418782640863406112660318638162327117097021744546537664101111619554483415463704278803259347173 : Int) * 1286323635733 + (1 : Int) * 15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440) * (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) = (2436520296755353979052895528918826120523384359402588729173740401984284482631231302378081934464341230227850587840582403050944544796997813492323418672773820350746853 : Int) * 15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 * 1286323635733 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) + ((q11EdgeS001G019082P05LogUp - q11EdgeS001G019082P05LogDown) / q11EdgeS001G019082P05LogDown)) = N3.frac (2436520296755353979052895528918826120523384359402588729173740401984284482631231302378081934464341230227850587840582403050944544796997813492323418672773820350746853) (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G019082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2436520296755353979052895528918826120523384359402588729173740401984284482631231302378081934464341230227850587840582403050944544796997813492323418672773820350746853 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440) * (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 : Int) = (1258752139120669649331977443086279665025465611054008312904701673874570421688062176826029292620294046572720019806552725197289425966201871549679847259502925689952466456785642908117 : Int) * 15526936897956309246596766925844869801018894204494405749367742112552448885685971593865767881523671847564286835979474920023123699692241869020351856303211143432765440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) + ((q11EdgeS001G019082P05LogUp - q11EdgeS001G019082P05LogDown) / q11EdgeS001G019082P05LogDown)) + ((q11EdgeS001G019082P05LogK : Rat) * L2.hi)) = N3.frac (1258752139120669649331977443086279665025465611054008312904701673874570421688062176826029292620294046572720019806552725197289425966201871549679847259502925689952466456785642908117) (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934661111652 : Int) * 1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 ≤ (1258752139119493706550576323291638719954863757326079888348439344271850904214671077284891484750192909433010721394807323887942240769669064484031708856627405509454064637909070190123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1243400857829177777770720223973549421065160457844540712920667530744812377652013720162339575498474502157293892585910060273654482916242064573786244888466326038921801816777527656448 rfl
  have hInt114 : (1258752139119493706550576323291638719954863757326079888348439344271850904214671077284891484750192909433010721394807323887942240769669064484031708856627405509454064637909070190123 : Int) * 1099511627776 < ((934661111652 : Int)+1) * 1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237363235374968535572019541751097128256862381176608517022392591988537316188582630876189618525007996733038027654442085877232405558436153220665645704414985705078198183222472343551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) + ((q11EdgeS001G019082P05LogK : Rat) * L2.lo))) = N3.frac (934661111652) 1099511627776 := root129_rdn_cert (934661111652 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934661111654 : Int)-1) * 1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 < (1258752139120669649331977443086279665025465611054008312904701673874570421688062176826029292620294046572720019806552725197289425966201871549679847259502925689952466456785642908117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1055599526374813627822820814285350308140773535098595998933575461544985306958295175515055239705371427408079643268243233486284762578902594589134427058120129134421394610393073057791 rfl
  have hInt118 : (1258752139120669649331977443086279665025465611054008312904701673874570421688062176826029292620294046572720019806552725197289425966201871549679847259502925689952466456785642908117 : Int) * 1099511627776 ≤ (934661111654 : Int) * 1480764093204146313342739765724646549322022839021149229943060122733349693840596351038529194023482498890331920240352146150886888474678217794451890592881311744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425164566829332685519918951439296241181249303922553231009484661188364386882301175523473954318111071482252276972108912664602125895775623205317463534761182609578605389606926942208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) + ((q11EdgeS001G019082P05LogUp - q11EdgeS001G019082P05LogDown) / q11EdgeS001G019082P05LogDown)) + ((q11EdgeS001G019082P05LogK : Rat) * L2.hi))) = N3.frac (934661111654) 1099511627776 := root129_rup_cert (934661111654 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G019082P05LogPositive.lo = N3.frac (233665277913) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G019082P05LogPositive.hi = N3.frac (467330555827) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934661111652 : Int) * 274877906944 = (233665277913 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) + ((q11EdgeS001G019082P05LogK : Rat) * L2.lo))) = q11EdgeS001G019082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934661111654 : Int) * 549755813888 = (467330555827 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P05LogY * q11EdgeS001G019082P05LogP6) / ((1 : Rat) - (q11EdgeS001G019082P05LogY ^ 2))))) + ((q11EdgeS001G019082P05LogUp - q11EdgeS001G019082P05LogDown) / q11EdgeS001G019082P05LogDown)) + ((q11EdgeS001G019082P05LogK : Rat) * L2.hi))) = q11EdgeS001G019082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G019082P05LogValue : QI := ⟨((233665277913 : Rat) / 274877906944), ((467330555827 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P05LogValue_exact : logI q11EdgeS001G019082P05LogArgument = q11EdgeS001G019082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P05LogArgument q11EdgeS001G019082P05LogK q11EdgeS001G019082P05LogPositive q11EdgeS001G019082P05LogValue q11EdgeS001G019082P05LogK_exact q11EdgeS001G019082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P05LogArgument = N3.frac (57362762151669634156368973457791280253209) (24516001352623501030126667763418506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24516001352623501030126667763418506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24516001352623501030126667763418506249999 rfl
  have hInt7 : (0 : Int) * 24516001352623501030126667763418506250000 < (57362762151669634156368973457791280253209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57362762151669634156368973457791280253208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P05LogPositive.lo = N3.frac (233665277913) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G019082P05LogPositive.hi = N3.frac (467330555827) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G019082P05LogValue.lo = N3.frac (233665277913) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G019082P05LogValue.hi = N3.frac (467330555827) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (233665277913 : Int) * 274877906944 = (233665277913 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G019082P05LogPositive.lo = q11EdgeS001G019082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467330555827 : Int) * 549755813888 = (467330555827 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G019082P05LogPositive.hi = q11EdgeS001G019082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P05AtanMagnitude : Rat := ((238947173686114097797 : Rat) / 16340451006250000000)
def q11EdgeS001G019082P05AtanReduced : Rat := ((16340451006250000000 : Rat) / 238947173686114097797)
def q11EdgeS001G019082P05AtanRatio : Rat := ((16340451006250000000 : Rat) / 238947173686114097797)
def q11EdgeS001G019082P05AtanDown : Rat := ((9398790749 : Rat) / 137438953472)
def q11EdgeS001G019082P05AtanUp : Rat := ((75190325993 : Rat) / 1099511627776)
def q11EdgeS001G019082P05AtanIndex : Nat := 0
theorem q11EdgeS001G019082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P05AtanArgument = q11EdgeS001G019082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P05AtanArgument = N3.frac (238947173686114097797) (16340451006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16340451006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16340451006249999999 rfl
  have hInt5 : (0 : Int) * 16340451006250000000 ≤ (238947173686114097797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238947173686114097797 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P05AtanMagnitude = N3.frac (238947173686114097797) (16340451006250000000) := rfl
  have hInt8 : (16340451006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16340451006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238947173686114097797 : Int) * 16340451006250000000 = (238947173686114097797 : Int) * 16340451006250000000 := rfl
  have hBridge11 : q11EdgeS001G019082P05AtanArgument = q11EdgeS001G019082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P05AtanMagnitude = q11EdgeS001G019082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P05AtanMagnitude = N3.frac (238947173686114097797) (16340451006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16340451006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16340451006249999999 rfl
  have hInt5 : (1 : Int) * 16340451006250000000 < (238947173686114097797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222606722679864097796 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (16340451006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 16340451006250000000 * (238947173686114097797 : Int) = (16340451006250000000 : Int) * 1 * (238947173686114097797 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P05AtanMagnitude) = N3.frac (16340451006250000000) (238947173686114097797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P05AtanReduced = N3.frac (16340451006250000000) (238947173686114097797) := rfl
  have hInt14 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16340451006250000000 : Int) * 238947173686114097797 = (16340451006250000000 : Int) * 238947173686114097797 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P05AtanMagnitude) = q11EdgeS001G019082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P05AtanIndex_exact : atIdx q11EdgeS001G019082P05AtanReduced = q11EdgeS001G019082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P05AtanReduced = N3.frac (16340451006250000000) (238947173686114097797) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (238947173686114097797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238947173686114097796 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (16340451006250000000 : Int) * 8 < (1 : Int) * 238947173686114097797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108223565636114097796 rfl
  have hBridge13 : q11EdgeS001G019082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P05AtanIndex]
theorem q11EdgeS001G019082P05AtanRatio_exact : (q11EdgeS001G019082P05AtanReduced - (q11EdgeS001G019082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P05AtanReduced * ((q11EdgeS001G019082P05AtanIndex : Rat) / 4)) = q11EdgeS001G019082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P05AtanReduced = N3.frac (16340451006250000000) (238947173686114097797) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((16340451006250000000 : Int) * 1 - (0 : Int) * 238947173686114097797) * (238947173686114097797 : Int) = (16340451006250000000 : Int) * 238947173686114097797 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P05AtanReduced - ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (16340451006250000000) (238947173686114097797) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16340451006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 238947173686114097797 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P05AtanReduced * ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P05AtanReduced * ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (16340451006250000000 : Int) * 1 * (238947173686114097797 : Int) = (16340451006250000000 : Int) * 238947173686114097797 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P05AtanReduced - ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P05AtanReduced * ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16340451006250000000) (238947173686114097797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P05AtanRatio = N3.frac (16340451006250000000) (238947173686114097797) := rfl
  have hInt35 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (238947173686114097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (16340451006250000000 : Int) * 238947173686114097797 = (16340451006250000000 : Int) * 238947173686114097797 := rfl
  have hBridge38 : ((q11EdgeS001G019082P05AtanReduced - ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P05AtanReduced * ((q11EdgeS001G019082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P05AtanDown_exact : rdn q11EdgeS001G019082P05AtanRatio = q11EdgeS001G019082P05AtanDown := by
  have hBridge1 : q11EdgeS001G019082P05AtanRatio = N3.frac (16340451006250000000) (238947173686114097797) := rfl
  have hInt2 : 0 < (238947173686114097797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75190325992 : Int) * 238947173686114097797 ≤ (16340451006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149951352536600960376 rfl
  have hInt4 : (16340451006250000000 : Int) * 1099511627776 < ((75190325992 : Int)+1) * 238947173686114097797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88995821149513137420 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P05AtanRatio) = N3.frac (75190325992) 1099511627776 := root129_rdn_cert (75190325992 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75190325992 : Int) * 137438953472 = (9398790749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P05AtanRatio) = q11EdgeS001G019082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P05AtanUp_exact : rup q11EdgeS001G019082P05AtanRatio = q11EdgeS001G019082P05AtanUp := by
  have hBridge1 : q11EdgeS001G019082P05AtanRatio = N3.frac (16340451006250000000) (238947173686114097797) := rfl
  have hInt2 : 0 < (238947173686114097797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75190325993 : Int)-1) * 238947173686114097797 < (16340451006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149951352536600960375 rfl
  have hInt4 : (16340451006250000000 : Int) * 1099511627776 ≤ (75190325993 : Int) * 238947173686114097797 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88995821149513137421 rfl
  have hBridge5 : (rup q11EdgeS001G019082P05AtanRatio) = N3.frac (75190325993) 1099511627776 := root129_rup_cert (75190325993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P05AtanUp = N3.frac (75190325993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75190325993 : Int) * 1099511627776 = (75190325993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P05AtanRatio) = q11EdgeS001G019082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P05AtanH0 : Rat := ((8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G019082P05AtanH1 : Rat := ((146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G019082P05AtanH2 : Rat := ((4655264997056180226598271965052556865375717178828574765446568682588477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G019082P05AtanH3 : Rat := ((35196386440219059082188378659941287607940758639 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G019082P05AtanH4 : Rat := ((206989089838372997573615 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G019082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P05AtanP1 : Rat := ((88337267543487981001 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G019082P05AtanP2 : Rat := ((7803472837049775073331714026543336962001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G019082P05AtanP3 : Rat := ((689337467774807169947175925476633818912001519774140546943001 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G019082P05AtanP4 : Rat := ((60894188318573665434409904551490831481508480598973989660721136506328476117924001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G019082P05AtanP5 : Rat := ((5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G019082P05AtanP6 : Rat := ((475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G019082P05AtanH6_exact : hsum (-q11EdgeS001G019082P05AtanDown ^ 2) 6 0 = q11EdgeS001G019082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge8 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (-88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P05AtanH5_exact : hsum (-q11EdgeS001G019082P05AtanDown ^ 2) 5 1 = q11EdgeS001G019082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge8 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (-88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-88337267543487981001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH6)) = q11EdgeS001G019082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P05AtanDown ^ 2) 5 0 q11EdgeS001G019082P05AtanH6 q11EdgeS001G019082P05AtanH5 q11EdgeS001G019082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_571204c3c3bf6854 : q11EdgeS001G019082P05AtanH4 = N3.frac (206989089838372997573615) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanH4_exact : hsum (-q11EdgeS001G019082P05AtanDown ^ 2) 4 2 = q11EdgeS001G019082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge8 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (-88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P05AtanH4 = N3.frac (206989089838372997573615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_571204c3c3bf6854
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-88337267543487981001 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-88337267543487981001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH5) = N3.frac (-88337267543487981001) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-88337267543487981001 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206989089838372997573615 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH5)) = N3.frac (206989089838372997573615) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206989089838372997573615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206989089838372997573615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH5)) = q11EdgeS001G019082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P05AtanDown ^ 2) 4 1 q11EdgeS001G019082P05AtanH5 q11EdgeS001G019082P05AtanH4 q11EdgeS001G019082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32599c242fdf040f : q11EdgeS001G019082P05AtanH3 = N3.frac (35196386440219059082188378659941287607940758639) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanH3_exact : hsum (-q11EdgeS001G019082P05AtanDown ^ 2) 3 3 = q11EdgeS001G019082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge8 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (-88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P05AtanH3 = N3.frac (35196386440219059082188378659941287607940758639) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_32599c242fdf040f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P05AtanH4 = N3.frac (206989089838372997573615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_571204c3c3bf6854
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-88337267543487981001 : Int) * (206989089838372997573615 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-18284850607635424857742726276245288218888615 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH4) = N3.frac (-18284850607635424857742726276245288218888615) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-18284850607635424857742726276245288218888615 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35196386440219059082188378659941287607940758639 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH4)) = N3.frac (35196386440219059082188378659941287607940758639) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35196386440219059082188378659941287607940758639 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35196386440219059082188378659941287607940758639 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH4)) = q11EdgeS001G019082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P05AtanDown ^ 2) 3 2 q11EdgeS001G019082P05AtanH4 q11EdgeS001G019082P05AtanH3 q11EdgeS001G019082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d74dde135ba4d4ae : q11EdgeS001G019082P05AtanH2 = N3.frac (4655264997056180226598271965052556865375717178828574765446568682588477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanH2_exact : hsum (-q11EdgeS001G019082P05AtanDown ^ 2) 2 4 = q11EdgeS001G019082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge8 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (-88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P05AtanH2 = N3.frac (4655264997056180226598271965052556865375717178828574765446568682588477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d74dde135ba4d4ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P05AtanH3 = N3.frac (35196386440219059082188378659941287607940758639) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_32599c242fdf040f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-88337267543487981001 : Int) * (35196386440219059082188378659941287607940758639 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3109152605533623565557679754718829766383618475315883380926358617639 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH3) = N3.frac (-3109152605533623565557679754718829766383618475315883380926358617639) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3109152605533623565557679754718829766383618475315883380926358617639 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4655264997056180226598271965052556865375717178828574765446568682588477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH3)) = N3.frac (4655264997056180226598271965052556865375717178828574765446568682588477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4655264997056180226598271965052556865375717178828574765446568682588477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4655264997056180226598271965052556865375717178828574765446568682588477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH3)) = q11EdgeS001G019082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P05AtanDown ^ 2) 2 3 q11EdgeS001G019082P05AtanH3 q11EdgeS001G019082P05AtanH2 q11EdgeS001G019082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3023208121db08b5 : q11EdgeS001G019082P05AtanH1 = N3.frac (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanH1_exact : hsum (-q11EdgeS001G019082P05AtanDown ^ 2) 1 5 = q11EdgeS001G019082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge8 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (-88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P05AtanH1 = N3.frac (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3023208121db08b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P05AtanH2 = N3.frac (4655264997056180226598271965052556865375717178828574765446568682588477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d74dde135ba4d4ae
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-88337267543487981001 : Int) * (4655264997056180226598271965052556865375717178828574765446568682588477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-411233389530786580951821652238535893451292745358456449098649673506589295315646787277525477 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH2) = N3.frac (-411233389530786580951821652238535893451292745358456449098649673506589295315646787277525477) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-411233389530786580951821652238535893451292745358456449098649673506589295315646787277525477 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH2)) = N3.frac (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH2)) = q11EdgeS001G019082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P05AtanDown ^ 2) 1 4 q11EdgeS001G019082P05AtanH2 q11EdgeS001G019082P05AtanH1 q11EdgeS001G019082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4220931f2fddb37c : q11EdgeS001G019082P05AtanH0 = N3.frac (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanH0_exact : hsum (-q11EdgeS001G019082P05AtanDown ^ 2) 0 6 = q11EdgeS001G019082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge8 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (-88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P05AtanH0 = N3.frac (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4220931f2fddb37c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P05AtanH1 = N3.frac (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3023208121db08b5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-88337267543487981001 : Int) * (146637301152114927771551601479813450107451581922401316643697739014262810781350221690336472603 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-12953538503729394731839822099873399905685104938874445153875312874946632591932936127923771551334122928356621015603 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH1) = N3.frac (-12953538503729394731839822099873399905685104938874445153875312874946632591932936127923771551334122928356621015603) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-12953538503729394731839822099873399905685104938874445153875312874946632591932936127923771551334122928356621015603 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH1)) = N3.frac (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P05AtanDown ^ 2)) * q11EdgeS001G019082P05AtanH1)) = q11EdgeS001G019082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P05AtanDown ^ 2) 0 5 q11EdgeS001G019082P05AtanH1 q11EdgeS001G019082P05AtanH0 q11EdgeS001G019082P05AtanH1_exact hBridge33
theorem q11EdgeS001G019082P05AtanP0_exact : (q11EdgeS001G019082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4dfe100bcf3f3e28 : q11EdgeS001G019082P05AtanP1 = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanP1_exact : (q11EdgeS001G019082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P05AtanP1 = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4dfe100bcf3f3e28
  have hBridge2 : q11EdgeS001G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge10 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (88337267543487981001 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05AtanP0 * (q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88337267543487981001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (88337267543487981001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P05AtanP0 * (q11EdgeS001G019082P05AtanDown ^ 2)) = q11EdgeS001G019082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05AtanDown ^ 2) 0 q11EdgeS001G019082P05AtanP0 q11EdgeS001G019082P05AtanP1 q11EdgeS001G019082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4dc41fee59686514 : q11EdgeS001G019082P05AtanP2 = N3.frac (7803472837049775073331714026543336962001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanP2_exact : (q11EdgeS001G019082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P05AtanP2 = N3.frac (7803472837049775073331714026543336962001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4dc41fee59686514
  have hBridge2 : q11EdgeS001G019082P05AtanP1 = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4dfe100bcf3f3e28
  have hBridge3 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge10 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88337267543487981001 : Int) * (88337267543487981001 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7803472837049775073331714026543336962001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05AtanP1 * (q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (7803472837049775073331714026543336962001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7803472837049775073331714026543336962001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7803472837049775073331714026543336962001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P05AtanP1 * (q11EdgeS001G019082P05AtanDown ^ 2)) = q11EdgeS001G019082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05AtanDown ^ 2) 1 q11EdgeS001G019082P05AtanP1 q11EdgeS001G019082P05AtanP2 q11EdgeS001G019082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_506fc08b239df58f : q11EdgeS001G019082P05AtanP3 = N3.frac (689337467774807169947175925476633818912001519774140546943001) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanP3_exact : (q11EdgeS001G019082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P05AtanP3 = N3.frac (689337467774807169947175925476633818912001519774140546943001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_506fc08b239df58f
  have hBridge2 : q11EdgeS001G019082P05AtanP2 = N3.frac (7803472837049775073331714026543336962001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4dc41fee59686514
  have hBridge3 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge10 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7803472837049775073331714026543336962001 : Int) * (88337267543487981001 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (689337467774807169947175925476633818912001519774140546943001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05AtanP2 * (q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (689337467774807169947175925476633818912001519774140546943001) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (689337467774807169947175925476633818912001519774140546943001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (689337467774807169947175925476633818912001519774140546943001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P05AtanP2 * (q11EdgeS001G019082P05AtanDown ^ 2)) = q11EdgeS001G019082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05AtanDown ^ 2) 2 q11EdgeS001G019082P05AtanP2 q11EdgeS001G019082P05AtanP3 q11EdgeS001G019082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_16f935e94a75112a : q11EdgeS001G019082P05AtanP4 = N3.frac (60894188318573665434409904551490831481508480598973989660721136506328476117924001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanP4_exact : (q11EdgeS001G019082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P05AtanP4 = N3.frac (60894188318573665434409904551490831481508480598973989660721136506328476117924001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_16f935e94a75112a
  have hBridge2 : q11EdgeS001G019082P05AtanP3 = N3.frac (689337467774807169947175925476633818912001519774140546943001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_506fc08b239df58f
  have hBridge3 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge10 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (689337467774807169947175925476633818912001519774140546943001 : Int) * (88337267543487981001 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (60894188318573665434409904551490831481508480598973989660721136506328476117924001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05AtanP3 * (q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (60894188318573665434409904551490831481508480598973989660721136506328476117924001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60894188318573665434409904551490831481508480598973989660721136506328476117924001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (60894188318573665434409904551490831481508480598973989660721136506328476117924001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P05AtanP3 * (q11EdgeS001G019082P05AtanDown ^ 2)) = q11EdgeS001G019082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05AtanDown ^ 2) 3 q11EdgeS001G019082P05AtanP3 q11EdgeS001G019082P05AtanP4 q11EdgeS001G019082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_416d3f64a6f5eeaf : q11EdgeS001G019082P05AtanP5 = N3.frac (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanP5_exact : (q11EdgeS001G019082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P05AtanP5 = N3.frac (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_416d3f64a6f5eeaf
  have hBridge2 : q11EdgeS001G019082P05AtanP4 = N3.frac (60894188318573665434409904551490831481508480598973989660721136506328476117924001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_16f935e94a75112a
  have hBridge3 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge10 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60894188318573665434409904551490831481508480598973989660721136506328476117924001 : Int) * (88337267543487981001 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05AtanP4 * (q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P05AtanP4 * (q11EdgeS001G019082P05AtanDown ^ 2)) = q11EdgeS001G019082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05AtanDown ^ 2) 4 q11EdgeS001G019082P05AtanP4 q11EdgeS001G019082P05AtanP5 q11EdgeS001G019082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_97867bc8c0a99b4f : q11EdgeS001G019082P05AtanP6 = N3.frac (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanP6_exact : (q11EdgeS001G019082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P05AtanP6 = N3.frac (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_97867bc8c0a99b4f
  have hBridge2 : q11EdgeS001G019082P05AtanP5 = N3.frac (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_416d3f64a6f5eeaf
  have hBridge3 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9398790749 : Int) * (9398790749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88337267543487981001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P05AtanDown ^ 2) = (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanDown) := pow_two q11EdgeS001G019082P05AtanDown
  have hBridge10 : (q11EdgeS001G019082P05AtanDown ^ 2) = N3.frac (88337267543487981001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5379226205341382406604419140845061445160892659883659037309915240922165258042754306688828691049905001 : Int) * (88337267543487981001 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P05AtanP5 * (q11EdgeS001G019082P05AtanDown ^ 2)) = N3.frac (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P05AtanP5 * (q11EdgeS001G019082P05AtanDown ^ 2)) = q11EdgeS001G019082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P05AtanDown ^ 2) 5 q11EdgeS001G019082P05AtanP5 q11EdgeS001G019082P05AtanP6 q11EdgeS001G019082P05AtanP5_exact hBridge19
def q11EdgeS001G019082P05AtanSeries : QI := ⟨((19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Rat) / (45045 * 2 ^ 481)), ((19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G019082P05AtanShifted : QI := ⟨((19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Rat) / (45045 * 2 ^ 481)), ((19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G019082P05AtanPositive : QI := ⟨((8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G019082P05AtanValue : QI := ⟨((1652035382487 : Rat) / 1099511627776), ((1652035382489 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a869960e4d9e4c0c : q11EdgeS001G019082P05AtanSeries.lo = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2d720490b29b725 : q11EdgeS001G019082P05AtanSeries.hi = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanSeries_exact : atser q11EdgeS001G019082P05AtanRatio = q11EdgeS001G019082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P05AtanRatio q11EdgeS001G019082P05AtanDown q11EdgeS001G019082P05AtanUp q11EdgeS001G019082P05AtanH0 q11EdgeS001G019082P05AtanP6 q11EdgeS001G019082P05AtanSeries
    q11EdgeS001G019082P05AtanDown_exact q11EdgeS001G019082P05AtanUp_exact q11EdgeS001G019082P05AtanH0_exact q11EdgeS001G019082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P05AtanDown = N3.frac (9398790749) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G019082P05AtanUp = N3.frac (75190325993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P05AtanH0 = N3.frac (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4220931f2fddb37c
  have hBridge7 : q11EdgeS001G019082P05AtanP6 = N3.frac (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_97867bc8c0a99b4f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9398790749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9398790749 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9398790749 : Int) * (8320051311991074711136499652204180667147616687795669787294906220676776141958716158632234466557566798421433783428557 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (78198421302347025765597580207378370713511667942651962399086162321719436122185492171669461797480208700952919647004391034019193 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanH0) = N3.frac (78198421302347025765597580207378370713511667942651962399086162321719436122185492171669461797480208700952919647004391034019193) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9398790749 : Int) * (475186144478183313489975703144439005454825130646763810638859382124563803225072774088293661077945023258246734926342886001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4466175138774526759155750542948723535263570975335520090220499340624206239412070353952821370934731052530199250185166713348160404749 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanP6) = N3.frac (4466175138774526759155750542948723535263570975335520090220499340624206239412070353952821370934731052530199250185166713348160404749) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4466175138774526759155750542948723535263570975335520090220499340624206239412070353952821370934731052530199250185166713348160404749 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4466175138774526759155750542948723535263570975335520090220499340624206239412070353952821370934731052530199250185166713348160404749 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanP6) / (13 : Rat)) = N3.frac (4466175138774526759155750542948723535263570975335520090220499340624206239412070353952821370934731052530199250185166713348160404749) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((78198421302347025765597580207378370713511667942651962399086162321719436122185492171669461797480208700952919647004391034019193 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4466175138774526759155750542948723535263570975335520090220499340624206239412070353952821370934731052530199250185166713348160404749 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanH0) - ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanP6) / (13 : Rat))) = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((78198421302347025765597580207378370713511667942651962399086162321719436122185492171669461797480208700952919647004391034019193 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4466175138774526759155750542948723535263570975335520090220499340624206239412070353952821370934731052530199250185166713348160404749 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19202643396119225266321782458370194809555518714302481458425808999940635441404542764908213337466063006710024594541528808279047974938449413492826756341 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanH0) + ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanP6) / (13 : Rat))) = N3.frac (19202643396119225266321782458370194809555518714302481458425808999940635441404542764908213337466063006710024594541528808279047974938449413492826756341) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75190325993 : Int) * 137438953472 - (9398790749 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G019082P05AtanUp - q11EdgeS001G019082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19202643396119225266321782458370194809555518714302481458425808999940635441404542764908213337466063006710024594541528808279047974938449413492826756341 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanH0) + ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P05AtanUp - q11EdgeS001G019082P05AtanDown)) = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P05AtanSeries.lo = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a869960e4d9e4c0c
  have hBridge52 : q11EdgeS001G019082P05AtanSeries.hi = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2d720490b29b725
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanH0) - ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanP6) / (13 : Rat))) = q11EdgeS001G019082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanH0) + ((q11EdgeS001G019082P05AtanDown * q11EdgeS001G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P05AtanUp - q11EdgeS001G019082P05AtanDown)) = q11EdgeS001G019082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6d76cd32d369ec58 : q11EdgeS001G019082P05AtanShifted.lo = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_181be67745de1a90 : q11EdgeS001G019082P05AtanShifted.hi = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanShifted_exact : atanS q11EdgeS001G019082P05AtanReduced = q11EdgeS001G019082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P05AtanReduced q11EdgeS001G019082P05AtanRatio q11EdgeS001G019082P05AtanIndex q11EdgeS001G019082P05AtanSeries q11EdgeS001G019082P05AtanShifted
    q11EdgeS001G019082P05AtanIndex_exact q11EdgeS001G019082P05AtanRatio_exact q11EdgeS001G019082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P05AtanSeries.lo = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a869960e4d9e4c0c
  have hBridge5 : q11EdgeS001G019082P05AtanSeries.hi = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2d720490b29b725
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P05AtanSeries.lo) = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P05AtanSeries.hi) = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P05AtanShifted.lo = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d76cd32d369ec58
  have hBridge17 : q11EdgeS001G019082P05AtanShifted.hi = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_181be67745de1a90
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P05AtanSeries.lo) = q11EdgeS001G019082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P05AtanSeries.hi) = q11EdgeS001G019082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26196be691e1bdcb : q11EdgeS001G019082P05AtanPositive.lo = N3.frac (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f603d998834089e6 : q11EdgeS001G019082P05AtanPositive.hi = N3.frac (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P05AtanPositive_exact : atanP q11EdgeS001G019082P05AtanMagnitude = q11EdgeS001G019082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P05AtanMagnitude q11EdgeS001G019082P05AtanReduced q11EdgeS001G019082P05AtanShifted q11EdgeS001G019082P05AtanPositive
    q11EdgeS001G019082P05AtanReduced_exact q11EdgeS001G019082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P05AtanMagnitude = N3.frac (238947173686114097797) (16340451006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16340451006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16340451006249999999 rfl
  have hInt7 : (1 : Int) * 16340451006250000000 < (238947173686114097797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222606722679864097796 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P05AtanShifted.lo = N3.frac (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d76cd32d369ec58
  have hBridge24 : q11EdgeS001G019082P05AtanShifted.hi = N3.frac (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_181be67745de1a90
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (19202643396375010034570966930126400207417355935005292201333310890763914550952135708135307161342846412017848655562501837855253131071387430136271656181 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P05AtanShifted.hi) = N3.frac (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (19202643396119194315728070750899753860204256079648382081878949924786410213344112239158974211818510113657924016855334773998244191733125910741221845771 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P05AtanShifted.lo) = N3.frac (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P05AtanPositive.lo = N3.frac (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26196be691e1bdcb
  have hBridge46 : q11EdgeS001G019082P05AtanPositive.hi = N3.frac (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f603d998834089e6
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P05AtanShifted.hi) = q11EdgeS001G019082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P05AtanShifted.lo) = q11EdgeS001G019082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P05AtanValue_exact : atanI q11EdgeS001G019082P05AtanArgument = q11EdgeS001G019082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P05AtanArgument q11EdgeS001G019082P05AtanMagnitude q11EdgeS001G019082P05AtanPositive q11EdgeS001G019082P05AtanValue
    q11EdgeS001G019082P05AtanMagnitude_exact q11EdgeS001G019082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P05AtanArgument = N3.frac (238947173686114097797) (16340451006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16340451006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16340451006249999999 rfl
  have hInt7 : (0 : Int) * 16340451006250000000 ≤ (238947173686114097797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238947173686114097797 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P05AtanPositive.lo = N3.frac (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26196be691e1bdcb
  have hBridge10 : q11EdgeS001G019082P05AtanPositive.hi = N3.frac (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f603d998834089e6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1652035382487 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104147631800899796877773987500196244090726269725497202841113441821680503823961462900945682297604713701862915087658396535290742231796654040250937393967892858404864 rfl
  have hInt13 : (8059797047593976750748862947831798899909623193920823212146394666576428437465708091620007164455919528525655711711841940288171361353821898996093373196720688190356639 : Int) * 1099511627776 < ((1652035382487 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5260047751232237336246922637867280266622683281374036850597100869637855856921901206407495037783533738480693394130319559409741532566540931852305862606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P05AtanPositive.lo) = N3.frac (1652035382487) 1099511627776 := root129_rdn_cert (1652035382487 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1652035382489 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104796742285912730864617872588013590711705189285211427421421585050532418362714143010827194940973282423505380660558689406585366379172332379098843411404597911093247 rfl
  have hInt17 : (8059797047598856048391553373966222824314510208834711034905618928801406704992573683078129067861599225980930608769034113717011101734336027350705806650370884420600673 : Int) * 1099511627776 ≤ (1652035382489 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5259398640747224402260078752779462920001704361814322626016792726409003942383148526297613525140165169759050928557419266538446908419165253513457956588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G019082P05AtanPositive.hi) = N3.frac (1652035382489) 1099511627776 := root129_rup_cert (1652035382489 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P05AtanValue.lo = N3.frac (1652035382487) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082P05AtanValue.hi = N3.frac (1652035382489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652035382487 : Int) * 1099511627776 = (1652035382487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P05AtanPositive.lo) = q11EdgeS001G019082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652035382489 : Int) * 1099511627776 = (1652035382489 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P05AtanPositive.hi) = q11EdgeS001G019082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P05 : EV := ⟨⟨((-792349941969 : Rat) / 1099511627776), ((-396174970983 : Rat) / 549755813888)⟩, ⟨((233665277913 : Rat) / 549755813888), ((467330555827 : Rat) / 1099511627776)⟩, ⟨((1652035382487 : Rat) / 1099511627776), ((1652035382489 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082P05AtU_exact : edge q11EdgeS001G019082P05U q11EdgeS001G019082Y = q11EdgeS001G019082P05 := by
  refine q11Edge082_exact q11EdgeS001G019082P05U q11EdgeS001G019082Y q11EdgeS001G019082P05LogArgument q11EdgeS001G019082P05AtanArgument q11EdgeS001G019082P05LogValue q11EdgeS001G019082P05AtanValue q11EdgeS001G019082P05
    q11EdgeS001G019082P05LogArgument_exact q11EdgeS001G019082P05AtanArgument_exact q11EdgeS001G019082P05LogValue_exact q11EdgeS001G019082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P05U = N3.frac (238947173686114097797) (156575864527785702500) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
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
  have hInt17 : 0 < (156575864527785702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156575864527785702499 rfl
  have hInt18 : (0 : Int) * 156575864527785702500 ≤ (238947173686114097797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238947173686114097797 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P05LogValue.lo = N3.frac (233665277913) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G019082P05LogValue.hi = N3.frac (467330555827) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (233665277913 : Int) * (549755813888 : Int) = (233665277913 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.lo) = N3.frac (233665277913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467330555827 : Int) * (1099511627776 : Int) = (467330555827 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.hi) = N3.frac (467330555827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P05AtanValue.lo = N3.frac (1652035382487) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082P05AtanValue.hi = N3.frac (1652035382489) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((233665277913 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-316090535975 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.lo) - (1 : Rat)) = N3.frac (-316090535975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3443139673547602306733493452800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238947173686114097797 : Int) * (-316090535975 : Int) * (3443139673547602306733493452800 : Int) = (-3021157608006208863506291869883 : Int) * 156575864527785702500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.lo) - (1 : Rat))) = N3.frac (-3021157608006208863506291869883) (3443139673547602306733493452800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1652035382487 : Int) * (2151962295967251441708433408 : Int) = (337437540351503784719296875 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.lo) = N3.frac (337437540351503784719296875) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3443139673547602306733493452800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3443139673547602306733493452800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3021157608006208863506291869883 : Int) * 2151962295967251441708433408 + (337437540351503784719296875 : Int) * 3443139673547602306733493452800) * (3443139673547602306733493452800 : Int) = (-2481257543443802807955416869883 : Int) * 3443139673547602306733493452800 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.lo)) = N3.frac (-2481257543443802807955416869883) (3443139673547602306733493452800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467330555827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632181071949 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.hi) - (1 : Rat)) = N3.frac (-632181071949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238947173686114097797 : Int) * (-632181071949 : Int) * (172156983677380115336674672640000 : Int) = (-151057880400071496001628479396353 : Int) * 156575864527785702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.hi) - (1 : Rat))) = N3.frac (-151057880400071496001628479396353) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1652035382489 : Int) * (2151962295967251441708433408 : Int) = (337437540351912295994453125 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.hi) = N3.frac (337437540351912295994453125) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-151057880400071496001628479396353 : Int) * 2151962295967251441708433408 + (337437540351912295994453125 : Int) * 172156983677380115336674672640000) * (172156983677380115336674672640000 : Int) = (-124062877171918512322072229396353 : Int) * 172156983677380115336674672640000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.hi)) = N3.frac (-124062877171918512322072229396353) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3443139673547602306733493452800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-792349941969 : Int) * 3443139673547602306733493452800 ≤ (-2481257543443802807955416869883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3229629944754150233013319892992 rfl
  have hInt80 : (-2481257543443802807955416869883 : Int) * 1099511627776 < ((-792349941969 : Int)+1) * 3443139673547602306733493452800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213509728793452073720173559807 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.lo))) = N3.frac (-792349941969) 1099511627776 := root129_rdn_cert (-792349941969 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172156983677380115336674672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-792349941966 : Int)-1) * 172156983677380115336674672640000 < (-124062877171918512322072229396353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115825757543993016033357774979071 rfl
  have hInt84 : (-124062877171918512322072229396353 : Int) * 1099511627776 ≤ (-792349941966 : Int) * 172156983677380115336674672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56331226133387099303316897660928 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.hi))) = N3.frac (-792349941966) 1099511627776 := root129_rup_cert (-792349941966 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P05.g.lo = N3.frac (-792349941969) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-792349941969 : Int) * 1099511627776 = (-792349941969 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.lo))) = q11EdgeS001G019082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P05.g.hi = N3.frac (-396174970983) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-792349941966 : Int) * 549755813888 = (-396174970983 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P05AtanValue.hi))) = q11EdgeS001G019082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P05.l.lo = N3.frac (233665277913) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233665277913 : Int) * 549755813888 = (233665277913 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.lo) = q11EdgeS001G019082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P05.l.hi = N3.frac (467330555827) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467330555827 : Int) * 1099511627776 = (467330555827 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P05LogValue.hi) = q11EdgeS001G019082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P05.a.lo = N3.frac (1652035382487) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1652035382487 : Int) * 1099511627776 = (1652035382487 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082P05AtanValue.lo = q11EdgeS001G019082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P05.a.hi = N3.frac (1652035382489) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1652035382489 : Int) * 1099511627776 = (1652035382489 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082P05AtanValue.hi = q11EdgeS001G019082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P05_exact : edge (q11EdgeS001G019082X - pinnedEdge 5) q11EdgeS001G019082Y = q11EdgeS001G019082P05 := by
  rw [q11EdgeS001G019082P05U_exact]
  exact q11EdgeS001G019082P05AtU_exact

end Li2Lean.P0.Q11Data
end
