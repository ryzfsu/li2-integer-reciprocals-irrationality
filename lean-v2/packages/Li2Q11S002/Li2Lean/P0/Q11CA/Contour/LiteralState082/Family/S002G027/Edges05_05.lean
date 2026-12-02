/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P05U : Rat := ((3810996825998153067557 : Rat) / 2517072936014286902500)
def q11EdgeS002G027082P05LogArgument : Rat := ((14747527267149301832144409559323449005948249 : Rat) / 6335656165215582447244245595583044506250000)
def q11EdgeS002G027082P05AtanArgument : Rat := ((3810996825998153067557 : Rat) / 473107238775000000000)
theorem q11EdgeS002G027082P05U_exact : q11EdgeS002G027082X - pinnedEdge 5 = q11EdgeS002G027082P05U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (28 : Int) * 5034145872028573805000) * (2517072936014286902500 : Int) = (3810996825998153067557 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 5) = N3.frac (3810996825998153067557) (2517072936014286902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P05U = N3.frac (3810996825998153067557) (2517072936014286902500) := rfl
  have hInt9 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3810996825998153067557 : Int) * 2517072936014286902500 = (3810996825998153067557 : Int) * 2517072936014286902500 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 5) = q11EdgeS002G027082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P05LogArgument_exact : q11EdgeS002G027082P05U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P05LogArgument := by
  have hBridge1 : q11EdgeS002G027082P05U = N3.frac (3810996825998153067557) (2517072936014286902500) := rfl
  have hInt2 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3810996825998153067557 : Int) * (3810996825998153067557 : Int) * (6335656165215582447244245595583044506250000 : Int) = (14523696807767996968643784559323449005948249 : Int) * 2517072936014286902500 * 2517072936014286902500 := rfl
  have hBridge6 : (q11EdgeS002G027082P05U * q11EdgeS002G027082P05U) = N3.frac (14523696807767996968643784559323449005948249) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05U ^ 2) = (q11EdgeS002G027082P05U * q11EdgeS002G027082P05U) := pow_two q11EdgeS002G027082P05U
  have hBridge8 : (q11EdgeS002G027082P05U ^ 2) = N3.frac (14523696807767996968643784559323449005948249) (6335656165215582447244245595583044506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14523696807767996968643784559323449005948249 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 6335656165215582447244245595583044506250000) * (6335656165215582447244245595583044506250000 : Int) = (14747527267149301832144409559323449005948249 : Int) * 6335656165215582447244245595583044506250000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P05U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (14747527267149301832144409559323449005948249) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P05LogArgument = N3.frac (14747527267149301832144409559323449005948249) (6335656165215582447244245595583044506250000) := rfl
  have hInt23 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14747527267149301832144409559323449005948249 : Int) * 6335656165215582447244245595583044506250000 = (14747527267149301832144409559323449005948249 : Int) * 6335656165215582447244245595583044506250000 := rfl
  have hBridge26 : ((q11EdgeS002G027082P05U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P05AtanArgument_exact : q11EdgeS002G027082P05U / q11EdgeS002G027082Y = q11EdgeS002G027082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P05U = N3.frac (3810996825998153067557) (2517072936014286902500) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3810996825998153067557 : Int) * 1006829174405714761 * (473107238775000000000 : Int) = (3810996825998153067557 : Int) * 2517072936014286902500 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P05U / q11EdgeS002G027082Y) = N3.frac (3810996825998153067557) (473107238775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P05AtanArgument = N3.frac (3810996825998153067557) (473107238775000000000) := rfl
  have hInt10 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3810996825998153067557 : Int) * 473107238775000000000 = (3810996825998153067557 : Int) * 473107238775000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P05U / q11EdgeS002G027082Y) = q11EdgeS002G027082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P05LogK : Int := 1
def q11EdgeS002G027082P05LogDown : Rat := ((1279668379117 : Rat) / 1099511627776)
def q11EdgeS002G027082P05LogUp : Rat := ((639834189559 : Rat) / 549755813888)
def q11EdgeS002G027082P05LogY : Rat := ((180156751341 : Rat) / 2379180006893)
theorem q11EdgeS002G027082P05LogK_exact : logRed q11EdgeS002G027082P05LogArgument = q11EdgeS002G027082P05LogK := by
  have hBridge1 : q11EdgeS002G027082P05LogArgument = N3.frac (14747527267149301832144409559323449005948249) (6335656165215582447244245595583044506250000) := rfl
  have hInt2 : (6335656165215582447244245595583044506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2635294473932816478044309965903036330885751 : Int) * 14747527267149301832144409559323449005948249 + (6134183437015740223975144423438639062174534 : Int) * 6335656165215582447244245595583044506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P05LogArgument.num = (14747527267149301832144409559323449005948249 : Int) ∧ q11EdgeS002G027082P05LogArgument.den = (6335656165215582447244245595583044506250000 : Nat) := N3.canonical hInt2 (-2635294473932816478044309965903036330885751) (6134183437015740223975144423438639062174534) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14747527267149301832144409559323449005948249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14747527267149301832144409559323449005948249 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14747527267149301832144409559323449005948249 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6335656165215582447244245595583044506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6335656165215582447244245595583044506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6335656165215582447244245595583044506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12671312330431164894488491191166089012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14747527267149301832144409559323449005948249 : Int) * 1 * (12671312330431164894488491191166089012500000 : Int) = (14747527267149301832144409559323449005948249 : Int) * 6335656165215582447244245595583044506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P05LogArgument / pow2z (1 : Int)) = N3.frac (14747527267149301832144409559323449005948249) (12671312330431164894488491191166089012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12671312330431164894488491191166089012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12671312330431164894488491191166089012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14747527267149301832144409559323449005948249 : Int) * 3 ≤ (4 : Int) * 12671312330431164894488491191166089012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6442667520276754081520736086694009032155253 rfl
  have hBridge42 : (q11EdgeS002G027082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12671312330431164894488491191166089012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12671312330431164894488491191166089012499999 rfl
  have hInt45 : (2 : Int) * 12671312330431164894488491191166089012500000 ≤ (14747527267149301832144409559323449005948249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18899957140585575707456246295638168992844747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14747527267149301832144409559323449005948249 : Int) - (Nat.log2 6335656165215582447244245595583044506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G027082P05LogDown_exact : rdn (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK) = q11EdgeS002G027082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogArgument = N3.frac (14747527267149301832144409559323449005948249) (6335656165215582447244245595583044506250000) := rfl
  have hInt10 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12671312330431164894488491191166089012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14747527267149301832144409559323449005948249 : Int) * 1 * (12671312330431164894488491191166089012500000 : Int) = (14747527267149301832144409559323449005948249 : Int) * 6335656165215582447244245595583044506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK) = N3.frac (14747527267149301832144409559323449005948249) (12671312330431164894488491191166089012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12671312330431164894488491191166089012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1279668379117 : Int) * 12671312330431164894488491191166089012500000 ≤ (14747527267149301832144409559323449005948249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6168974410799025859698538054670212444464224 rfl
  have hInt18 : (14747527267149301832144409559323449005948249 : Int) * 1099511627776 < ((1279668379117 : Int)+1) * 12671312330431164894488491191166089012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6502337919632139034789953136495876568035775 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK)) = N3.frac (1279668379117) 1099511627776 := root129_rdn_cert (1279668379117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P05LogDown = N3.frac (1279668379117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279668379117 : Int) * 1099511627776 = (1279668379117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK)) = q11EdgeS002G027082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P05LogUp_exact : rup (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK) = q11EdgeS002G027082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogArgument = N3.frac (14747527267149301832144409559323449005948249) (6335656165215582447244245595583044506250000) := rfl
  have hInt10 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12671312330431164894488491191166089012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14747527267149301832144409559323449005948249 : Int) * 1 * (12671312330431164894488491191166089012500000 : Int) = (14747527267149301832144409559323449005948249 : Int) * 6335656165215582447244245595583044506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK) = N3.frac (14747527267149301832144409559323449005948249) (12671312330431164894488491191166089012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12671312330431164894488491191166089012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1279668379118 : Int)-1) * 12671312330431164894488491191166089012500000 < (14747527267149301832144409559323449005948249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168974410799025859698538054670212444464223 rfl
  have hInt18 : (14747527267149301832144409559323449005948249 : Int) * 1099511627776 ≤ (1279668379118 : Int) * 12671312330431164894488491191166089012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6502337919632139034789953136495876568035776 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK)) = N3.frac (1279668379118) 1099511627776 := root129_rup_cert (1279668379118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P05LogUp = N3.frac (639834189559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279668379118 : Int) * 549755813888 = (639834189559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P05LogArgument / pow2z q11EdgeS002G027082P05LogK)) = q11EdgeS002G027082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P05LogY_exact : logCoordinate q11EdgeS002G027082P05LogDown = q11EdgeS002G027082P05LogY := by
  have hBridge1 : q11EdgeS002G027082P05LogDown = N3.frac (1279668379117) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1279668379117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (180156751341 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P05LogDown - (1 : Rat)) = N3.frac (180156751341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1279668379117 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2379180006893 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P05LogDown + (1 : Rat)) = N3.frac (2379180006893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180156751341 : Int) * 1099511627776 * (2379180006893 : Int) = (180156751341 : Int) * 1099511627776 * (2379180006893 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P05LogDown - (1 : Rat)) / (q11EdgeS002G027082P05LogDown + (1 : Rat))) = N3.frac (180156751341) (2379180006893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P05LogDown = ((q11EdgeS002G027082P05LogDown - (1 : Rat)) / (q11EdgeS002G027082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P05LogDown = N3.frac (180156751341) (2379180006893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt23 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180156751341 : Int) * 2379180006893 = (180156751341 : Int) * 2379180006893 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P05LogDown = q11EdgeS002G027082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P05LogH0 : Rat := ((320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884 : Rat) / 319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695)
def q11EdgeS002G027082P05LogH1 : Rat := ((56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607 : Rat) / 169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165)
def q11EdgeS002G027082P05LogH2 : Rat := ((2003270057931955006294911961461564375525742060479601315916506330286305295264 : Rat) / 9975312260955934837790039024579640884839590724282969894346625272039815181695)
def q11EdgeS002G027082P05LogH3 : Rat := ((354032749973726510715290382379228648682223369321895 : Rat) / 2467174864490363287039443081715278216557543442421277)
def q11EdgeS002G027082P05LogH4 : Rat := ((62557580652676816950332468 : Rat) / 560389253014738177223831451)
def q11EdgeS002G027082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P05LogP1 : Rat := ((32456455053742905298281 : Rat) / 5660497505199375527513449)
def q11EdgeS002G027082P05LogP2 : Rat := ((1053421474655633377654137577609999981581554961 : Rat) / 32041232006368354377135624437860756059188875875601)
def q11EdgeS002G027082P05LogP3 : Rat := ((34190326744808135769922745063360390162680734268950917527429500322041 : Rat) / 181369313835562451596182527719629834269810740441508543533575004946178457849)
def q11EdgeS002G027082P05LogP4 : Rat := ((1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521 : Rat) / 1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201)
def q11EdgeS002G027082P05LogP5 : Rat := ((36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401 : Rat) / 5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249)
def q11EdgeS002G027082P05LogP6 : Rat := ((1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681 : Rat) / 32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801)
theorem q11EdgeS002G027082P05LogH6_exact : hsum (q11EdgeS002G027082P05LogY ^ 2) 6 0 = q11EdgeS002G027082P05LogH6 := by
  have hBridge1 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt2 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge6 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge8 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P05LogH5_exact : hsum (q11EdgeS002G027082P05LogY ^ 2) 5 1 = q11EdgeS002G027082P05LogH5 := by
  have hBridge1 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt2 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge6 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge8 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32456455053742905298281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5660497505199375527513449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH6)) = q11EdgeS002G027082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 5 0 q11EdgeS002G027082P05LogH6 q11EdgeS002G027082P05LogH5 q11EdgeS002G027082P05LogH6_exact hBridge32
theorem q11EdgeS002G027082P05LogH4_exact : hsum (q11EdgeS002G027082P05LogY ^ 2) 4 2 = q11EdgeS002G027082P05LogH4 := by
  have hBridge1 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt2 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge6 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge8 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogH4 = N3.frac (62557580652676816950332468) (560389253014738177223831451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62265472557193130802647939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32456455053742905298281 : Int) * (1 : Int) * (62265472557193130802647939 : Int) = (32456455053742905298281 : Int) * 5660497505199375527513449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH5) = N3.frac (32456455053742905298281) (62265472557193130802647939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62265472557193130802647939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (560389253014738177223831451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62265472557193130802647939 + (32456455053742905298281 : Int) * 9) * (560389253014738177223831451 : Int) = (62557580652676816950332468 : Int) * 9 * 62265472557193130802647939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH5)) = N3.frac (62557580652676816950332468) (560389253014738177223831451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560389253014738177223831451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560389253014738177223831451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62557580652676816950332468 : Int) * 560389253014738177223831451 = (62557580652676816950332468 : Int) * 560389253014738177223831451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH5)) = q11EdgeS002G027082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 4 1 q11EdgeS002G027082P05LogH5 q11EdgeS002G027082P05LogH4 q11EdgeS002G027082P05LogH5_exact hBridge32
theorem q11EdgeS002G027082P05LogH3_exact : hsum (q11EdgeS002G027082P05LogY ^ 2) 3 3 = q11EdgeS002G027082P05LogH3 := by
  have hBridge1 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt2 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge6 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge8 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogH3 = N3.frac (354032749973726510715290382379228648682223369321895) (2467174864490363287039443081715278216557543442421277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P05LogH4 = N3.frac (62557580652676816950332468) (560389253014738177223831451) := rfl
  have hInt19 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (560389253014738177223831451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (352453552070051898148491868816468316651077634631611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32456455053742905298281 : Int) * (62557580652676816950332468 : Int) * (352453552070051898148491868816468316651077634631611 : Int) = (225599700524944652399787651822904575877962098612 : Int) * 5660497505199375527513449 * 560389253014738177223831451 := rfl
  have hBridge23 : ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH4) = N3.frac (225599700524944652399787651822904575877962098612) (352453552070051898148491868816468316651077634631611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352453552070051898148491868816468316651077634631611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2467174864490363287039443081715278216557543442421277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 352453552070051898148491868816468316651077634631611 + (225599700524944652399787651822904575877962098612 : Int) * 7) * (2467174864490363287039443081715278216557543442421277 : Int) = (354032749973726510715290382379228648682223369321895 : Int) * 7 * 352453552070051898148491868816468316651077634631611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH4)) = N3.frac (354032749973726510715290382379228648682223369321895) (2467174864490363287039443081715278216557543442421277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2467174864490363287039443081715278216557543442421277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2467174864490363287039443081715278216557543442421277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354032749973726510715290382379228648682223369321895 : Int) * 2467174864490363287039443081715278216557543442421277 = (354032749973726510715290382379228648682223369321895 : Int) * 2467174864490363287039443081715278216557543442421277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH4)) = q11EdgeS002G027082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 3 2 q11EdgeS002G027082P05LogH4 q11EdgeS002G027082P05LogH3 q11EdgeS002G027082P05LogH4_exact hBridge32
theorem q11EdgeS002G027082P05LogH2_exact : hsum (q11EdgeS002G027082P05LogY ^ 2) 2 4 = q11EdgeS002G027082P05LogH2 := by
  have hBridge1 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt2 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge6 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge8 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogH2 = N3.frac (2003270057931955006294911961461564375525742060479601315916506330286305295264) (9975312260955934837790039024579640884839590724282969894346625272039815181695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P05LogH3 = N3.frac (354032749973726510715290382379228648682223369321895) (2467174864490363287039443081715278216557543442421277) := rfl
  have hInt19 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2467174864490363287039443081715278216557543442421277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1995062452191186967558007804915928176967918144856593978869325054407963036339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32456455053742905298281 : Int) * (354032749973726510715290382379228648682223369321895 : Int) * (1995062452191186967558007804915928176967918144856593978869325054407963036339 : Int) = (1641521148153607747380831309127239711564783124601467409436255175668451785 : Int) * 5660497505199375527513449 * 2467174864490363287039443081715278216557543442421277 := rfl
  have hBridge23 : ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH3) = N3.frac (1641521148153607747380831309127239711564783124601467409436255175668451785) (1995062452191186967558007804915928176967918144856593978869325054407963036339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1995062452191186967558007804915928176967918144856593978869325054407963036339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9975312260955934837790039024579640884839590724282969894346625272039815181695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1995062452191186967558007804915928176967918144856593978869325054407963036339 + (1641521148153607747380831309127239711564783124601467409436255175668451785 : Int) * 5) * (9975312260955934837790039024579640884839590724282969894346625272039815181695 : Int) = (2003270057931955006294911961461564375525742060479601315916506330286305295264 : Int) * 5 * 1995062452191186967558007804915928176967918144856593978869325054407963036339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH3)) = N3.frac (2003270057931955006294911961461564375525742060479601315916506330286305295264) (9975312260955934837790039024579640884839590724282969894346625272039815181695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9975312260955934837790039024579640884839590724282969894346625272039815181695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9975312260955934837790039024579640884839590724282969894346625272039815181695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2003270057931955006294911961461564375525742060479601315916506330286305295264 : Int) * 9975312260955934837790039024579640884839590724282969894346625272039815181695 = (2003270057931955006294911961461564375525742060479601315916506330286305295264 : Int) * 9975312260955934837790039024579640884839590724282969894346625272039815181695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH3)) = q11EdgeS002G027082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 2 3 q11EdgeS002G027082P05LogH3 q11EdgeS002G027082P05LogH2 q11EdgeS002G027082P05LogH3_exact hBridge32
theorem q11EdgeS002G027082P05LogH1_exact : hsum (q11EdgeS002G027082P05LogY ^ 2) 1 5 = q11EdgeS002G027082P05LogH1 := by
  have hBridge1 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt2 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge6 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge8 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogH1 = N3.frac (56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607) (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P05LogH2 = N3.frac (2003270057931955006294911961461564375525742060479601315916506330286305295264) (9975312260955934837790039024579640884839590724282969894346625272039815181695) := rfl
  have hInt19 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9975312260955934837790039024579640884839590724282969894346625272039815181695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56465230166725811208392560749623303234835085222041925744737417795154179440212506087111612443491116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32456455053742905298281 : Int) * (2003270057931955006294911961461564375525742060479601315916506330286305295264 : Int) * (56465230166725811208392560749623303234835085222041925744737417795154179440212506087111612443491116055 : Int) = (65019044595777443734154477323722325144699498689544622635038206967244352685364682108499531696641184 : Int) * 5660497505199375527513449 * 9975312260955934837790039024579640884839590724282969894346625272039815181695 := rfl
  have hBridge23 : ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH2) = N3.frac (65019044595777443734154477323722325144699498689544622635038206967244352685364682108499531696641184) (56465230166725811208392560749623303234835085222041925744737417795154179440212506087111612443491116055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56465230166725811208392560749623303234835085222041925744737417795154179440212506087111612443491116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56465230166725811208392560749623303234835085222041925744737417795154179440212506087111612443491116055 + (65019044595777443734154477323722325144699498689544622635038206967244352685364682108499531696641184 : Int) * 3) * (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 : Int) = (56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607 : Int) * 3 * 56465230166725811208392560749623303234835085222041925744737417795154179440212506087111612443491116055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH2)) = N3.frac (56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607) (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607 : Int) * 169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 = (56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607 : Int) * 169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH2)) = q11EdgeS002G027082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 1 4 q11EdgeS002G027082P05LogH2 q11EdgeS002G027082P05LogH1 q11EdgeS002G027082P05LogH2_exact hBridge32
theorem q11EdgeS002G027082P05LogH0_exact : hsum (q11EdgeS002G027082P05LogY ^ 2) 0 6 = q11EdgeS002G027082P05LogH0 := by
  have hBridge1 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt2 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge6 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge8 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P05LogH0 = N3.frac (320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884) (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P05LogH1 = N3.frac (56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607) (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165) := rfl
  have hInt19 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32456455053742905298281 : Int) * (56660287300513143539595024181594470210269183718110559612642532416055912498268600133437111038581039607 : Int) * (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) = (612997356033754924922092700452670947275506689393198332290604919276193417299377663273410422368021024760160083033076470005189 : Int) * 5660497505199375527513449 * 169395690500177433625177682248869909704505255666125777234212253385462538320637518261334837330473348165 := rfl
  have hBridge23 : ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH1) = N3.frac (612997356033754924922092700452670947275506689393198332290604919276193417299377663273410422368021024760160083033076470005189) (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 + (612997356033754924922092700452670947275506689393198332290604919276193417299377663273410422368021024760160083033076470005189 : Int) * 1) * (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) = (320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884 : Int) * 1 * 319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH1)) = N3.frac (320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884) (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884 : Int) * 319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 = (320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884 : Int) * 319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P05LogY ^ 2) * q11EdgeS002G027082P05LogH1)) = q11EdgeS002G027082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 0 5 q11EdgeS002G027082P05LogH1 q11EdgeS002G027082P05LogH0 q11EdgeS002G027082P05LogH1_exact hBridge32
theorem q11EdgeS002G027082P05LogP0_exact : (q11EdgeS002G027082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P05LogP0 := by
  have hBridge1 : q11EdgeS002G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P05LogP1_exact : (q11EdgeS002G027082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P05LogP1 := by
  have hBridge1 : q11EdgeS002G027082P05LogP1 = N3.frac (32456455053742905298281) (5660497505199375527513449) := rfl
  have hBridge2 : q11EdgeS002G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt4 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge8 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge10 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32456455053742905298281 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 1 * 5660497505199375527513449 := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogP0 * (q11EdgeS002G027082P05LogY ^ 2)) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32456455053742905298281 : Int) * 5660497505199375527513449 = (32456455053742905298281 : Int) * 5660497505199375527513449 := rfl
  have hBridge19 : (q11EdgeS002G027082P05LogP0 * (q11EdgeS002G027082P05LogY ^ 2)) = q11EdgeS002G027082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 0 q11EdgeS002G027082P05LogP0 q11EdgeS002G027082P05LogP1 q11EdgeS002G027082P05LogP0_exact hBridge19
theorem q11EdgeS002G027082P05LogP2_exact : (q11EdgeS002G027082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P05LogP2 := by
  have hBridge1 : q11EdgeS002G027082P05LogP2 = N3.frac (1053421474655633377654137577609999981581554961) (32041232006368354377135624437860756059188875875601) := rfl
  have hBridge2 : q11EdgeS002G027082P05LogP1 = N3.frac (32456455053742905298281) (5660497505199375527513449) := rfl
  have hBridge3 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt4 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge8 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge10 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge9.trans hBridge8
  have hInt11 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32041232006368354377135624437860756059188875875601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32456455053742905298281 : Int) * (32456455053742905298281 : Int) * (32041232006368354377135624437860756059188875875601 : Int) = (1053421474655633377654137577609999981581554961 : Int) * 5660497505199375527513449 * 5660497505199375527513449 := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogP1 * (q11EdgeS002G027082P05LogY ^ 2)) = N3.frac (1053421474655633377654137577609999981581554961) (32041232006368354377135624437860756059188875875601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32041232006368354377135624437860756059188875875601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32041232006368354377135624437860756059188875875601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1053421474655633377654137577609999981581554961 : Int) * 32041232006368354377135624437860756059188875875601 = (1053421474655633377654137577609999981581554961 : Int) * 32041232006368354377135624437860756059188875875601 := rfl
  have hBridge19 : (q11EdgeS002G027082P05LogP1 * (q11EdgeS002G027082P05LogY ^ 2)) = q11EdgeS002G027082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 1 q11EdgeS002G027082P05LogP1 q11EdgeS002G027082P05LogP2 q11EdgeS002G027082P05LogP1_exact hBridge19
theorem q11EdgeS002G027082P05LogP3_exact : (q11EdgeS002G027082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P05LogP3 := by
  have hBridge1 : q11EdgeS002G027082P05LogP3 = N3.frac (34190326744808135769922745063360390162680734268950917527429500322041) (181369313835562451596182527719629834269810740441508543533575004946178457849) := rfl
  have hBridge2 : q11EdgeS002G027082P05LogP2 = N3.frac (1053421474655633377654137577609999981581554961) (32041232006368354377135624437860756059188875875601) := rfl
  have hBridge3 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt4 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge8 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge10 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge9.trans hBridge8
  have hInt11 : (32041232006368354377135624437860756059188875875601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181369313835562451596182527719629834269810740441508543533575004946178457849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1053421474655633377654137577609999981581554961 : Int) * (32456455053742905298281 : Int) * (181369313835562451596182527719629834269810740441508543533575004946178457849 : Int) = (34190326744808135769922745063360390162680734268950917527429500322041 : Int) * 32041232006368354377135624437860756059188875875601 * 5660497505199375527513449 := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogP2 * (q11EdgeS002G027082P05LogY ^ 2)) = N3.frac (34190326744808135769922745063360390162680734268950917527429500322041) (181369313835562451596182527719629834269810740441508543533575004946178457849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181369313835562451596182527719629834269810740441508543533575004946178457849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181369313835562451596182527719629834269810740441508543533575004946178457849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34190326744808135769922745063360390162680734268950917527429500322041 : Int) * 181369313835562451596182527719629834269810740441508543533575004946178457849 = (34190326744808135769922745063360390162680734268950917527429500322041 : Int) * 181369313835562451596182527719629834269810740441508543533575004946178457849 := rfl
  have hBridge19 : (q11EdgeS002G027082P05LogP2 * (q11EdgeS002G027082P05LogY ^ 2)) = q11EdgeS002G027082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 2 q11EdgeS002G027082P05LogP2 q11EdgeS002G027082P05LogP3 q11EdgeS002G027082P05LogP2_exact hBridge19
theorem q11EdgeS002G027082P05LogP4_exact : (q11EdgeS002G027082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P05LogP4 := by
  have hBridge1 : q11EdgeS002G027082P05LogP4 = N3.frac (1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521) (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201) := rfl
  have hBridge2 : q11EdgeS002G027082P05LogP3 = N3.frac (34190326744808135769922745063360390162680734268950917527429500322041) (181369313835562451596182527719629834269810740441508543533575004946178457849) := rfl
  have hBridge3 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt4 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge8 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge10 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge9.trans hBridge8
  have hInt11 : (181369313835562451596182527719629834269810740441508543533575004946178457849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34190326744808135769922745063360390162680734268950917527429500322041 : Int) * (32456455053742905298281 : Int) * (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 : Int) = (1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521 : Int) * 181369313835562451596182527719629834269810740441508543533575004946178457849 * 5660497505199375527513449 := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogP3 * (q11EdgeS002G027082P05LogY ^ 2)) = N3.frac (1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521) (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521 : Int) * 1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 = (1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521 : Int) * 1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 := rfl
  have hBridge19 : (q11EdgeS002G027082P05LogP3 * (q11EdgeS002G027082P05LogY ^ 2)) = q11EdgeS002G027082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 3 q11EdgeS002G027082P05LogP3 q11EdgeS002G027082P05LogP4 q11EdgeS002G027082P05LogP3_exact hBridge19
theorem q11EdgeS002G027082P05LogP5_exact : (q11EdgeS002G027082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P05LogP5 := by
  have hBridge1 : q11EdgeS002G027082P05LogP5 = N3.frac (36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401) (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249) := rfl
  have hBridge2 : q11EdgeS002G027082P05LogP4 = N3.frac (1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521) (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201) := rfl
  have hBridge3 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt4 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge8 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge10 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge9.trans hBridge8
  have hInt11 : (1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109696803265649234613895664303604142965212680687249137198772551691236385659117654663711521 : Int) * (32456455053742905298281 : Int) * (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 : Int) = (36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401 : Int) * 1026640548485923840152592013629514604269728822218944104449771232639166898912954656129302044427111201 * 5660497505199375527513449 := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogP4 * (q11EdgeS002G027082P05LogY ^ 2)) = N3.frac (36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401) (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401 : Int) * 5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 = (36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401 : Int) * 5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 := rfl
  have hBridge19 : (q11EdgeS002G027082P05LogP4 * (q11EdgeS002G027082P05LogY ^ 2)) = q11EdgeS002G027082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 4 q11EdgeS002G027082P05LogP4 q11EdgeS002G027082P05LogP5 q11EdgeS002G027082P05LogP4_exact hBridge19
theorem q11EdgeS002G027082P05LogP6_exact : (q11EdgeS002G027082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P05LogP6 := by
  have hBridge1 : q11EdgeS002G027082P05LogP6 = N3.frac (1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681) (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801) := rfl
  have hBridge2 : q11EdgeS002G027082P05LogP5 = N3.frac (36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401) (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249) := rfl
  have hBridge3 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hInt4 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge8 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge10 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge9.trans hBridge8
  have hInt11 : (5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36016824418473727636741295757223459920411893193284261466057556079080746900444579396333295963519983371255041195401 : Int) * (32456455053742905298281 : Int) * (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 : Int) = (1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681 : Int) * 5811296263441090425724843593124629314765746218983455945097068744422489612597871134137120846643903138102820219196033746042249 * 5660497505199375527513449 := rfl
  have hBridge15 : (q11EdgeS002G027082P05LogP5 * (q11EdgeS002G027082P05LogY ^ 2)) = N3.frac (1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681) (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681 : Int) * 32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 = (1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681 : Int) * 32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 := rfl
  have hBridge19 : (q11EdgeS002G027082P05LogP5 * (q11EdgeS002G027082P05LogY ^ 2)) = q11EdgeS002G027082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05LogY ^ 2) 5 q11EdgeS002G027082P05LogP5 q11EdgeS002G027082P05LogP6 q11EdgeS002G027082P05LogP5_exact hBridge19
def q11EdgeS002G027082P05LogPositive : QI := ⟨((928957626683 : Rat) / 1099511627776), ((928957626685 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P05LogPositive_exact : logPos q11EdgeS002G027082P05LogArgument q11EdgeS002G027082P05LogK = q11EdgeS002G027082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P05LogArgument q11EdgeS002G027082P05LogK q11EdgeS002G027082P05LogDown q11EdgeS002G027082P05LogUp q11EdgeS002G027082P05LogY q11EdgeS002G027082P05LogH0 q11EdgeS002G027082P05LogP6 q11EdgeS002G027082P05LogPositive
    q11EdgeS002G027082P05LogDown_exact q11EdgeS002G027082P05LogUp_exact q11EdgeS002G027082P05LogY_exact q11EdgeS002G027082P05LogH0_exact q11EdgeS002G027082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P05LogDown = N3.frac (1279668379117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P05LogUp = N3.frac (639834189559) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G027082P05LogY = N3.frac (180156751341) (2379180006893) := rfl
  have hBridge7 : q11EdgeS002G027082P05LogH0 = N3.frac (320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884) (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695) := rfl
  have hBridge8 : q11EdgeS002G027082P05LogP6 = N3.frac (1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681) (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1279668379117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279668379116 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2379180006893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379180006892 rfl
  have hInt15 : (0 : Int) * 2379180006893 ≤ (180156751341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180156751341 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G027082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180156751341 : Int) * (320234291845293728339788490322307283259391548733483275312629385862513122110182290040815056987782693620415272138814932502328884 : Int) * (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 : Int) = (57692369686833806257618079807529698175555455248135029911279616305722317353353680031065058962716711209516341223871327029239763658190033444 : Int) * 2379180006893 * 319621294489259973414866397621854612312116042044090076980338780943236928692882912377541646565414672595655112055781856032323695 := rfl
  have hBridge21 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0) = N3.frac (57692369686833806257618079807529698175555455248135029911279616305722317353353680031065058962716711209516341223871327029239763658190033444) (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (57692369686833806257618079807529698175555455248135029911279616305722317353353680031065058962716711209516341223871327029239763658190033444 : Int) * (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 : Int) = (115384739373667612515236159615059396351110910496270059822559232611444634706707360062130117925433422419032682447742654058479527316380066888 : Int) * 1 * 760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) = N3.frac (115384739373667612515236159615059396351110910496270059822559232611444634706707360062130117925433422419032682447742654058479527316380066888) (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (78262717110598013440090006713140051467650694930657123729876904513274370080074021786620679940421824022550156791628372796491210650552190425850797898432121068979293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180156751341 : Int) * (1168978442916742493590998406130038072523346102927011719758533711842175458387991923994940539915275242111917323299322333151847322710405681 : Int) * (78262717110598013440090006713140051467650694930657123729876904513274370080074021786620679940421824022550156791628372796491210650552190425850797898432121068979293 : Int) = (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221 : Int) * 2379180006893 * 32894828001182745327355367467648308876651157896376353344494616174342832736627273150013402145856741831706569215307371109112173772241686889511869706801 := rfl
  have hBridge31 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) = N3.frac (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221) (78262717110598013440090006713140051467650694930657123729876904513274370080074021786620679940421824022550156791628372796491210650552190425850797898432121068979293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2379180006893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (180156751341 : Int) * (180156751341 : Int) * (5660497505199375527513449 : Int) = (32456455053742905298281 : Int) * 2379180006893 * 2379180006893 := rfl
  have hBridge36 : (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) = N3.frac (32456455053742905298281) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G027082P05LogY ^ 2) = (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogY) := pow_two q11EdgeS002G027082P05LogY
  have hBridge38 : (q11EdgeS002G027082P05LogY ^ 2) = N3.frac (32456455053742905298281) (5660497505199375527513449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5660497505199375527513449 - (32456455053742905298281 : Int) * 1) * (5660497505199375527513449 : Int) = (5628041050145632622215168 : Int) * 1 * 5660497505199375527513449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2)) = N3.frac (5628041050145632622215168) (5660497505199375527513449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78262717110598013440090006713140051467650694930657123729876904513274370080074021786620679940421824022550156791628372796491210650552190425850797898432121068979293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5660497505199375527513449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77813970272011702447147423789755939682902484906330108878245286112885695766475173946850732257004094351562793985886754201382106612466906178205040716300777450110976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5628041050145632622215168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221 : Int) * 5660497505199375527513449 * (77813970272011702447147423789755939682902484906330108878245286112885695766475173946850732257004094351562793985886754201382106612466906178205040716300777450110976 : Int) = (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221 : Int) * 78262717110598013440090006713140051467650694930657123729876904513274370080074021786620679940421824022550156791628372796491210650552190425850797898432121068979293 * (5628041050145632622215168 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))) = N3.frac (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221) (77813970272011702447147423789755939682902484906330108878245286112885695766475173946850732257004094351562793985886754201382106612466906178205040716300777450110976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77813970272011702447147423789755939682902484906330108878245286112885695766475173946850732257004094351562793985886754201382106612466906178205040716300777450110976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221 : Int) * (38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 : Int) = (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221 : Int) * 1 * 77813970272011702447147423789755939682902484906330108878245286112885695766475173946850732257004094351562793985886754201382106612466906178205040716300777450110976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2)))) = N3.frac (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221) (38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G027082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G027082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G027082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G027082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639834189559 : Int) * 1099511627776 - (1279668379117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G027082P05LogUp - q11EdgeS002G027082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1279668379117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1279668379117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1279668379117 : Int) = (1 : Int) * 1099511627776 * (1279668379117 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G027082P05LogUp - q11EdgeS002G027082P05LogDown) / q11EdgeS002G027082P05LogDown) = N3.frac (1) (1279668379117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((115384739373667612515236159615059396351110910496270059822559232611444634706707360062130117925433422419032682447742654058479527316380066888 : Int) * 38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 - (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221 : Int) * 760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635) * (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) = (324695024877666614260195411511556727189720680659190356808531493140366567778111582134443952160943189825321822748318513715994371367376470573594685578909459991826437 : Int) * 760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 * 38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) = N3.frac (324695024877666614260195411511556727189720680659190356808531493140366567778111582134443952160943189825321822748318513715994371367376470573594685578909459991826437) (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G027082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((324695024877666614260195411511556727189720680659190356808531493140366567778111582134443952160943189825321822748318513715994371367376470573594685578909459991826437 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840) * (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 : Int) = (172419520634529609497763160488615336771617941993919573200367248226042088570674206495659860615808836438831850274631500462557492087676829880589243982946520388780133512083290603253 : Int) * 2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) + ((q11EdgeS002G027082P05LogK : Rat) * L2.lo)) = N3.frac (172419520634529609497763160488615336771617941993919573200367248226042088570674206495659860615808836438831850274631500462557492087676829880589243982946520388780133512083290603253) (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((115384739373667612515236159615059396351110910496270059822559232611444634706707360062130117925433422419032682447742654058479527316380066888 : Int) * 38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 + (210599358663540940183601786009096599142451388282303042668730934487116551093298153751472674191596527000730260906386319287445318912335138425150768221 : Int) * 760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635) * (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) = (324695024877689780189648401014976923386181681285096026461242546475060128180905164955064214957855851819482898366288594044694073862498089558675042444136226576330747 : Int) * 760436593626107126463650832642638135328184087577874107159995321470005653049265316950441449693897850521534067702725763635488222300907229635 * 38906985136005851223573711894877969841451242453165054439122643056442847883237586973425366128502047175781396992943377100691053306233453089102520358150388725055488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) = N3.frac (324695024877689780189648401014976923386181681285096026461242546475060128180905164955064214957855851819482898366288594044694073862498089558675042444136226576330747) (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1279668379117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((324695024877689780189648401014976923386181681285096026461242546475060128180905164955064214957855851819482898366288594044694073862498089558675042444136226576330747 : Int) * 1279668379117 + (1 : Int) * 2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840) * (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) = (324695024879361997943404956360873328613170890908851276577448405876510306405661225588552454170978012704832336051410992951334999048992066124320136548411317529014267 : Int) * 2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 * 1279668379117 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) + ((q11EdgeS002G027082P05LogUp - q11EdgeS002G027082P05LogDown) / q11EdgeS002G027082P05LogDown)) = N3.frac (324695024879361997943404956360873328613170890908851276577448405876510306405661225588552454170978012704832336051410992951334999048992066124320136548411317529014267) (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G027082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((324695024879361997943404956360873328613170890908851276577448405876510306405661225588552454170978012704832336051410992951334999048992066124320136548411317529014267 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840) * (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 : Int) = (172419520634691293885480353046121604628287059387783175658386193068482485511067786820043868894046454900731503560626992618587060236883704851145833004757499989408840312515330949387 : Int) * 2139884182480321817296554154218288341279818334924077994151745368104356633578067283538395137067612594667976834611885740538007931842839919900638619698271379878051840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) + ((q11EdgeS002G027082P05LogUp - q11EdgeS002G027082P05LogDown) / q11EdgeS002G027082P05LogDown)) + ((q11EdgeS002G027082P05LogK : Rat) * L2.hi)) = N3.frac (172419520634691293885480353046121604628287059387783175658386193068482485511067786820043868894046454900731503560626992618587060236883704851145833004757499989408840312515330949387) (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928957626683 : Int) * 204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 ≤ (172419520634529609497763160488615336771617941993919573200367248226042088570674206495659860615808836438831850274631500462557492087676829880589243982946520388780133512083290603253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202209511318620398374243347103389570661957999839545697524212739455258687046911585807462518757599775778447318437192766287523667977328609702832209070674702569306616073151030755328 rfl
  have hInt114 : (172419520634529609497763160488615336771617941993919573200367248226042088570674206495659860615808836438831850274631500462557492087676829880589243982946520388780133512083290603253 : Int) * 1099511627776 < ((928957626683 : Int)+1) * 204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865747172926405796036551942391406709240495541244821632409705470465021447090497354692168844215695362221248706427318526358008872307460539156795035682049814693383926848969244671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) + ((q11EdgeS002G027082P05LogK : Rat) * L2.lo))) = N3.frac (928957626683) 1099511627776 := root129_rdn_cert (928957626683 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928957626685 : Int)-1) * 204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 < (172419520634691293885480353046121604628287059387783175658386193068482485511067786820043868894046454900731503560626992618587060236883704851145833004757499989408840312515330949387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175908117151969883848512506466536516446963956794519926325190982721250527116976549153810822716701526292709596367882930394416733374479807554484953040717757322180077115851839373311 rfl
  have hInt118 : (172419520634691293885480353046121604628287059387783175658386193068482485511067786820043868894046454900731503560626992618587060236883704851145833004757499989408840312515330949387 : Int) * 1099511627776 ≤ (928957626685 : Int) * 204075258491546804170279899045780977371198495380790519156622444925723708494002083162154687601815471140668567143620084813881676849636070241989004106356752384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28167141339576920321767392579244460924234538586270592831431462204473181377025534008343864885113944847958970775737154419464943475156262687504051065638995061819922884148160626688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) + ((q11EdgeS002G027082P05LogUp - q11EdgeS002G027082P05LogDown) / q11EdgeS002G027082P05LogDown)) + ((q11EdgeS002G027082P05LogK : Rat) * L2.hi))) = N3.frac (928957626685) 1099511627776 := root129_rup_cert (928957626685 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G027082P05LogPositive.lo = N3.frac (928957626683) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G027082P05LogPositive.hi = N3.frac (928957626685) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928957626683 : Int) * 1099511627776 = (928957626683 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) + ((q11EdgeS002G027082P05LogK : Rat) * L2.lo))) = q11EdgeS002G027082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928957626685 : Int) * 1099511627776 = (928957626685 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P05LogY * q11EdgeS002G027082P05LogP6) / ((1 : Rat) - (q11EdgeS002G027082P05LogY ^ 2))))) + ((q11EdgeS002G027082P05LogUp - q11EdgeS002G027082P05LogDown) / q11EdgeS002G027082P05LogDown)) + ((q11EdgeS002G027082P05LogK : Rat) * L2.hi))) = q11EdgeS002G027082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G027082P05LogValue : QI := ⟨((928957626683 : Rat) / 1099511627776), ((928957626685 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P05LogValue_exact : logI q11EdgeS002G027082P05LogArgument = q11EdgeS002G027082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P05LogArgument q11EdgeS002G027082P05LogK q11EdgeS002G027082P05LogPositive q11EdgeS002G027082P05LogValue q11EdgeS002G027082P05LogK_exact q11EdgeS002G027082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P05LogArgument = N3.frac (14747527267149301832144409559323449005948249) (6335656165215582447244245595583044506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6335656165215582447244245595583044506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6335656165215582447244245595583044506249999 rfl
  have hInt7 : (0 : Int) * 6335656165215582447244245595583044506250000 < (14747527267149301832144409559323449005948249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14747527267149301832144409559323449005948248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P05LogPositive.lo = N3.frac (928957626683) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082P05LogPositive.hi = N3.frac (928957626685) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082P05LogValue.lo = N3.frac (928957626683) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082P05LogValue.hi = N3.frac (928957626685) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (928957626683 : Int) * 1099511627776 = (928957626683 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082P05LogPositive.lo = q11EdgeS002G027082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (928957626685 : Int) * 1099511627776 = (928957626685 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082P05LogPositive.hi = q11EdgeS002G027082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P05AtanMagnitude : Rat := ((3810996825998153067557 : Rat) / 473107238775000000000)
def q11EdgeS002G027082P05AtanReduced : Rat := ((473107238775000000000 : Rat) / 3810996825998153067557)
def q11EdgeS002G027082P05AtanRatio : Rat := ((473107238775000000000 : Rat) / 3810996825998153067557)
def q11EdgeS002G027082P05AtanDown : Rat := ((136496285347 : Rat) / 1099511627776)
def q11EdgeS002G027082P05AtanUp : Rat := ((34124071337 : Rat) / 274877906944)
def q11EdgeS002G027082P05AtanIndex : Nat := 0
theorem q11EdgeS002G027082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P05AtanArgument = q11EdgeS002G027082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P05AtanArgument = N3.frac (3810996825998153067557) (473107238775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt5 : (0 : Int) * 473107238775000000000 ≤ (3810996825998153067557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3810996825998153067557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P05AtanMagnitude = N3.frac (3810996825998153067557) (473107238775000000000) := rfl
  have hInt8 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3810996825998153067557 : Int) * 473107238775000000000 = (3810996825998153067557 : Int) * 473107238775000000000 := rfl
  have hBridge11 : q11EdgeS002G027082P05AtanArgument = q11EdgeS002G027082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P05AtanMagnitude = q11EdgeS002G027082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P05AtanMagnitude = N3.frac (3810996825998153067557) (473107238775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt5 : (1 : Int) * 473107238775000000000 < (3810996825998153067557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3337889587223153067556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 473107238775000000000 * (3810996825998153067557 : Int) = (473107238775000000000 : Int) * 1 * (3810996825998153067557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P05AtanMagnitude) = N3.frac (473107238775000000000) (3810996825998153067557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P05AtanReduced = N3.frac (473107238775000000000) (3810996825998153067557) := rfl
  have hInt14 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473107238775000000000 : Int) * 3810996825998153067557 = (473107238775000000000 : Int) * 3810996825998153067557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P05AtanMagnitude) = q11EdgeS002G027082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P05AtanIndex_exact : atIdx q11EdgeS002G027082P05AtanReduced = q11EdgeS002G027082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P05AtanReduced = N3.frac (473107238775000000000) (3810996825998153067557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3810996825998153067557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3810996825998153067556 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (473107238775000000000 : Int) * 8 < (1 : Int) * 3810996825998153067557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26138915798153067556 rfl
  have hBridge13 : q11EdgeS002G027082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082P05AtanIndex]
theorem q11EdgeS002G027082P05AtanRatio_exact : (q11EdgeS002G027082P05AtanReduced - (q11EdgeS002G027082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P05AtanReduced * ((q11EdgeS002G027082P05AtanIndex : Rat) / 4)) = q11EdgeS002G027082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P05AtanReduced = N3.frac (473107238775000000000) (3810996825998153067557) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((473107238775000000000 : Int) * 1 - (0 : Int) * 3810996825998153067557) * (3810996825998153067557 : Int) = (473107238775000000000 : Int) * 3810996825998153067557 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082P05AtanReduced - ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (473107238775000000000) (3810996825998153067557) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (473107238775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3810996825998153067557 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082P05AtanReduced * ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P05AtanReduced * ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (473107238775000000000 : Int) * 1 * (3810996825998153067557 : Int) = (473107238775000000000 : Int) * 3810996825998153067557 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P05AtanReduced - ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P05AtanReduced * ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (473107238775000000000) (3810996825998153067557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P05AtanRatio = N3.frac (473107238775000000000) (3810996825998153067557) := rfl
  have hInt35 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3810996825998153067557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (473107238775000000000 : Int) * 3810996825998153067557 = (473107238775000000000 : Int) * 3810996825998153067557 := rfl
  have hBridge38 : ((q11EdgeS002G027082P05AtanReduced - ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P05AtanReduced * ((q11EdgeS002G027082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P05AtanDown_exact : rdn q11EdgeS002G027082P05AtanRatio = q11EdgeS002G027082P05AtanDown := by
  have hBridge1 : q11EdgeS002G027082P05AtanRatio = N3.frac (473107238775000000000) (3810996825998153067557) := rfl
  have hInt2 : 0 < (3810996825998153067557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136496285347 : Int) * 3810996825998153067557 ≤ (473107238775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153745010156359812721 rfl
  have hInt4 : (473107238775000000000 : Int) * 1099511627776 < ((136496285347 : Int)+1) * 3810996825998153067557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3657251815841793254835 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P05AtanRatio) = N3.frac (136496285347) 1099511627776 := root129_rdn_cert (136496285347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136496285347 : Int) * 1099511627776 = (136496285347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P05AtanRatio) = q11EdgeS002G027082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P05AtanUp_exact : rup q11EdgeS002G027082P05AtanRatio = q11EdgeS002G027082P05AtanUp := by
  have hBridge1 : q11EdgeS002G027082P05AtanRatio = N3.frac (473107238775000000000) (3810996825998153067557) := rfl
  have hInt2 : 0 < (3810996825998153067557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136496285348 : Int)-1) * 3810996825998153067557 < (473107238775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153745010156359812720 rfl
  have hInt4 : (473107238775000000000 : Int) * 1099511627776 ≤ (136496285348 : Int) * 3810996825998153067557 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3657251815841793254836 rfl
  have hBridge5 : (rup q11EdgeS002G027082P05AtanRatio) = N3.frac (136496285348) 1099511627776 := root129_rup_cert (136496285348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P05AtanUp = N3.frac (34124071337) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136496285348 : Int) * 274877906944 = (34124071337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P05AtanRatio) = q11EdgeS002G027082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P05AtanH0 : Rat := ((8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G027082P05AtanH1 : Rat := ((2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G027082P05AtanH2 : Rat := ((1211105899366056914745446056280622932567616825068081458636585413674762871613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G027082P05AtanH3 : Rat := ((142976199616380126116810346569607167287416126312559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G027082P05AtanH4 : Rat := ((13130502892539154099574255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P05AtanP1 : Rat := ((18631235913529646910409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082P05AtanP2 : Rat := ((347122951665596896646123834486539799272547281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082P05AtanP3 : Rat := ((6467329603482484666256347674176326206451906066339422246113023547929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082P05AtanP4 : Rat := ((120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082P05AtanP5 : Rat := ((2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082P05AtanP6 : Rat := ((41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082P05AtanH6_exact : hsum (-q11EdgeS002G027082P05AtanDown ^ 2) 6 0 = q11EdgeS002G027082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge8 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (-18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P05AtanH5_exact : hsum (-q11EdgeS002G027082P05AtanDown ^ 2) 5 1 = q11EdgeS002G027082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge8 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (-18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18631235913529646910409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH6)) = q11EdgeS002G027082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P05AtanDown ^ 2) 5 0 q11EdgeS002G027082P05AtanH6 q11EdgeS002G027082P05AtanH5 q11EdgeS002G027082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a1e76304a58cc1d : q11EdgeS002G027082P05AtanH4 = N3.frac (13130502892539154099574255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanH4_exact : hsum (-q11EdgeS002G027082P05AtanDown ^ 2) 4 2 = q11EdgeS002G027082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge8 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (-18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P05AtanH4 = N3.frac (13130502892539154099574255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a1e76304a58cc1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18631235913529646910409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18631235913529646910409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH5) = N3.frac (-18631235913529646910409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18631235913529646910409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13130502892539154099574255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH5)) = N3.frac (13130502892539154099574255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13130502892539154099574255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13130502892539154099574255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH5)) = q11EdgeS002G027082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P05AtanDown ^ 2) 4 1 q11EdgeS002G027082P05AtanH5 q11EdgeS002G027082P05AtanH4 q11EdgeS002G027082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00bf0f979771681e : q11EdgeS002G027082P05AtanH3 = N3.frac (142976199616380126116810346569607167287416126312559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanH3_exact : hsum (-q11EdgeS002G027082P05AtanDown ^ 2) 3 3 = q11EdgeS002G027082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge8 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (-18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P05AtanH3 = N3.frac (142976199616380126116810346569607167287416126312559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00bf0f979771681e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P05AtanH4 = N3.frac (13130502892539154099574255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a1e76304a58cc1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18631235913529646910409 : Int) * (13130502892539154099574255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-244637497054180397907778838472121665503027920295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH4) = N3.frac (-244637497054180397907778838472121665503027920295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-244637497054180397907778838472121665503027920295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142976199616380126116810346569607167287416126312559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH4)) = N3.frac (142976199616380126116810346569607167287416126312559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142976199616380126116810346569607167287416126312559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142976199616380126116810346569607167287416126312559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH4)) = q11EdgeS002G027082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P05AtanDown ^ 2) 3 2 q11EdgeS002G027082P05AtanH4 q11EdgeS002G027082P05AtanH3 q11EdgeS002G027082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26e11338a5919cfc : q11EdgeS002G027082P05AtanH2 = N3.frac (1211105899366056914745446056280622932567616825068081458636585413674762871613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanH2_exact : hsum (-q11EdgeS002G027082P05AtanDown ^ 2) 2 4 = q11EdgeS002G027082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge8 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (-18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P05AtanH2 = N3.frac (1211105899366056914745446056280622932567616825068081458636585413674762871613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26e11338a5919cfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P05AtanH3 = N3.frac (142976199616380126116810346569607167287416126312559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00bf0f979771681e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18631235913529646910409 : Int) * (142976199616380126116810346569607167287416126312559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2663823305072685131155822346843919780165903093344495868337536764204526631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH3) = N3.frac (-2663823305072685131155822346843919780165903093344495868337536764204526631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2663823305072685131155822346843919780165903093344495868337536764204526631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211105899366056914745446056280622932567616825068081458636585413674762871613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH3)) = N3.frac (1211105899366056914745446056280622932567616825068081458636585413674762871613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211105899366056914745446056280622932567616825068081458636585413674762871613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211105899366056914745446056280622932567616825068081458636585413674762871613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH3)) = q11EdgeS002G027082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P05AtanDown ^ 2) 2 3 q11EdgeS002G027082P05AtanH3 q11EdgeS002G027082P05AtanH2 q11EdgeS002G027082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31b1de5f60e95280 : q11EdgeS002G027082P05AtanH1 = N3.frac (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanH1_exact : hsum (-q11EdgeS002G027082P05AtanDown ^ 2) 1 5 = q11EdgeS002G027082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge8 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (-18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P05AtanH1 = N3.frac (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b1de5f60e95280
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P05AtanH2 = N3.frac (1211105899366056914745446056280622932567616825068081458636585413674762871613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26e11338a5919cfc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18631235913529646910409 : Int) * (1211105899366056914745446056280622932567616825068081458636585413674762871613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-22564399727356502020984679133599537405676765358159829339040849340597208909241407171794530180319717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH2) = N3.frac (-22564399727356502020984679133599537405676765358159829339040849340597208909241407171794530180319717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-22564399727356502020984679133599537405676765358159829339040849340597208909241407171794530180319717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH2)) = N3.frac (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH2)) = q11EdgeS002G027082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P05AtanDown ^ 2) 1 4 q11EdgeS002G027082P05AtanH2 q11EdgeS002G027082P05AtanH1 q11EdgeS002G027082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7804b39224ae68e : q11EdgeS002G027082P05AtanH0 = N3.frac (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanH0_exact : hsum (-q11EdgeS002G027082P05AtanDown ^ 2) 0 6 = q11EdgeS002G027082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge8 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (-18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P05AtanH0 = N3.frac (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7804b39224ae68e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P05AtanH1 = N3.frac (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b1de5f60e95280
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18631235913529646910409 : Int) * (2444500626761294643145265391492233154960446957963774119949792207694066574367398428104726680231425563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-45544067867960763838199571609572911022048588582390945000511773997253808490373464449479383260877794700225809865552613385267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH1) = N3.frac (-45544067867960763838199571609572911022048588582390945000511773997253808490373464449479383260877794700225809865552613385267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-45544067867960763838199571609572911022048588582390945000511773997253808490373464449479383260877794700225809865552613385267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH1)) = N3.frac (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P05AtanDown ^ 2)) * q11EdgeS002G027082P05AtanH1)) = q11EdgeS002G027082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P05AtanDown ^ 2) 0 5 q11EdgeS002G027082P05AtanH1 q11EdgeS002G027082P05AtanH0 q11EdgeS002G027082P05AtanH1_exact hBridge33
theorem q11EdgeS002G027082P05AtanP0_exact : (q11EdgeS002G027082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ddb72c0181c82bd : q11EdgeS002G027082P05AtanP1 = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanP1_exact : (q11EdgeS002G027082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P05AtanP1 = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ddb72c0181c82bd
  have hBridge2 : q11EdgeS002G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge10 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18631235913529646910409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05AtanP0 * (q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18631235913529646910409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18631235913529646910409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P05AtanP0 * (q11EdgeS002G027082P05AtanDown ^ 2)) = q11EdgeS002G027082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05AtanDown ^ 2) 0 q11EdgeS002G027082P05AtanP0 q11EdgeS002G027082P05AtanP1 q11EdgeS002G027082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6969328a8c56e6b7 : q11EdgeS002G027082P05AtanP2 = N3.frac (347122951665596896646123834486539799272547281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanP2_exact : (q11EdgeS002G027082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P05AtanP2 = N3.frac (347122951665596896646123834486539799272547281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6969328a8c56e6b7
  have hBridge2 : q11EdgeS002G027082P05AtanP1 = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ddb72c0181c82bd
  have hBridge3 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge10 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18631235913529646910409 : Int) * (18631235913529646910409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (347122951665596896646123834486539799272547281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05AtanP1 * (q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (347122951665596896646123834486539799272547281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347122951665596896646123834486539799272547281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (347122951665596896646123834486539799272547281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P05AtanP1 * (q11EdgeS002G027082P05AtanDown ^ 2)) = q11EdgeS002G027082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05AtanDown ^ 2) 1 q11EdgeS002G027082P05AtanP1 q11EdgeS002G027082P05AtanP2 q11EdgeS002G027082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e87469fc76fa0bbf : q11EdgeS002G027082P05AtanP3 = N3.frac (6467329603482484666256347674176326206451906066339422246113023547929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanP3_exact : (q11EdgeS002G027082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P05AtanP3 = N3.frac (6467329603482484666256347674176326206451906066339422246113023547929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e87469fc76fa0bbf
  have hBridge2 : q11EdgeS002G027082P05AtanP2 = N3.frac (347122951665596896646123834486539799272547281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6969328a8c56e6b7
  have hBridge3 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge10 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347122951665596896646123834486539799272547281 : Int) * (18631235913529646910409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6467329603482484666256347674176326206451906066339422246113023547929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05AtanP2 * (q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (6467329603482484666256347674176326206451906066339422246113023547929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6467329603482484666256347674176326206451906066339422246113023547929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6467329603482484666256347674176326206451906066339422246113023547929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P05AtanP2 * (q11EdgeS002G027082P05AtanDown ^ 2)) = q11EdgeS002G027082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05AtanDown ^ 2) 2 q11EdgeS002G027082P05AtanP2 q11EdgeS002G027082P05AtanP3 q11EdgeS002G027082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_302e706b48a4b2cb : q11EdgeS002G027082P05AtanP4 = N3.frac (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanP4_exact : (q11EdgeS002G027082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P05AtanP4 = N3.frac (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_302e706b48a4b2cb
  have hBridge2 : q11EdgeS002G027082P05AtanP3 = N3.frac (6467329603482484666256347674176326206451906066339422246113023547929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e87469fc76fa0bbf
  have hBridge3 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge10 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6467329603482484666256347674176326206451906066339422246113023547929 : Int) * (18631235913529646910409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05AtanP3 * (q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P05AtanP3 * (q11EdgeS002G027082P05AtanDown ^ 2)) = q11EdgeS002G027082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05AtanDown ^ 2) 3 q11EdgeS002G027082P05AtanP3 q11EdgeS002G027082P05AtanP4 q11EdgeS002G027082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_807be168b1c9924a : q11EdgeS002G027082P05AtanP5 = N3.frac (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanP5_exact : (q11EdgeS002G027082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P05AtanP5 = N3.frac (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_807be168b1c9924a
  have hBridge2 : q11EdgeS002G027082P05AtanP4 = N3.frac (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_302e706b48a4b2cb
  have hBridge3 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge10 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120494343573036319323508245101757383554061828779622995729537848568161307705755058380492961 : Int) * (18631235913529646910409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05AtanP4 * (q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P05AtanP4 * (q11EdgeS002G027082P05AtanDown ^ 2)) = q11EdgeS002G027082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05AtanDown ^ 2) 4 q11EdgeS002G027082P05AtanP4 q11EdgeS002G027082P05AtanP5 q11EdgeS002G027082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_369a3052b23514b8 : q11EdgeS002G027082P05AtanP6 = N3.frac (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanP6_exact : (q11EdgeS002G027082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P05AtanP6 = N3.frac (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_369a3052b23514b8
  have hBridge2 : q11EdgeS002G027082P05AtanP5 = N3.frac (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_807be168b1c9924a
  have hBridge3 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136496285347 : Int) * (136496285347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18631235913529646910409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P05AtanDown ^ 2) = (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanDown) := pow_two q11EdgeS002G027082P05AtanDown
  have hBridge10 : (q11EdgeS002G027082P05AtanDown ^ 2) = N3.frac (18631235913529646910409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2244958541355134467828701913660309790866335627397081356072498877759841306980062821552342404366659912948022131049 : Int) * (18631235913529646910409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P05AtanP5 * (q11EdgeS002G027082P05AtanDown ^ 2)) = N3.frac (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P05AtanP5 * (q11EdgeS002G027082P05AtanDown ^ 2)) = q11EdgeS002G027082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P05AtanDown ^ 2) 5 q11EdgeS002G027082P05AtanP5 q11EdgeS002G027082P05AtanP6 q11EdgeS002G027082P05AtanP5_exact hBridge19
def q11EdgeS002G027082P05AtanSeries : QI := ⟨((19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Rat) / (45045 * 2 ^ 520)), ((19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G027082P05AtanShifted : QI := ⟨((19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Rat) / (45045 * 2 ^ 520)), ((19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G027082P05AtanPositive : QI := ⟨((4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G027082P05AtanValue : QI := ⟨((795653663485 : Rat) / 549755813888), ((397826831743 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_529bcc3fb5a4d3ce : q11EdgeS002G027082P05AtanSeries.lo = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95b168f8ca12972d : q11EdgeS002G027082P05AtanSeries.hi = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanSeries_exact : atser q11EdgeS002G027082P05AtanRatio = q11EdgeS002G027082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P05AtanRatio q11EdgeS002G027082P05AtanDown q11EdgeS002G027082P05AtanUp q11EdgeS002G027082P05AtanH0 q11EdgeS002G027082P05AtanP6 q11EdgeS002G027082P05AtanSeries
    q11EdgeS002G027082P05AtanDown_exact q11EdgeS002G027082P05AtanUp_exact q11EdgeS002G027082P05AtanH0_exact q11EdgeS002G027082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P05AtanDown = N3.frac (136496285347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P05AtanUp = N3.frac (34124071337) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G027082P05AtanH0 = N3.frac (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7804b39224ae68e
  have hBridge7 : q11EdgeS002G027082P05AtanP6 = N3.frac (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_369a3052b23514b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (136496285347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136496285347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (136496285347 : Int) * (8901951759703177499319560359380863233530381983570868526957722896416090201797981274942241765854799791225178681020017451162573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1215083347537673691969712609152640176175144117423397136452242906274565971826708064553079093015977913672628015975569395032806201094717831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanH0) = N3.frac (1215083347537673691969712609152640176175144117423397136452242906274565971826708064553079093015977913672628015975569395032806201094717831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (136496285347 : Int) * (41826352200080912339379296452894005433517600676934056465178788477839167389005423727238239013104807441724323603618673979454458960189041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5709141704926365447164009753498325109599186859945591332373254081442890777902581267603754968582541468983092348310101845277379845621464253398282227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanP6) = N3.frac (5709141704926365447164009753498325109599186859945591332373254081442890777902581267603754968582541468983092348310101845277379845621464253398282227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5709141704926365447164009753498325109599186859945591332373254081442890777902581267603754968582541468983092348310101845277379845621464253398282227 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5709141704926365447164009753498325109599186859945591332373254081442890777902581267603754968582541468983092348310101845277379845621464253398282227 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanP6) / (13 : Rat)) = N3.frac (5709141704926365447164009753498325109599186859945591332373254081442890777902581267603754968582541468983092348310101845277379845621464253398282227) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1215083347537673691969712609152640176175144117423397136452242906274565971826708064553079093015977913672628015975569395032806201094717831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5709141704926365447164009753498325109599186859945591332373254081442890777902581267603754968582541468983092348310101845277379845621464253398282227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanH0) - ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanP6) / (13 : Rat))) = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1215083347537673691969712609152640176175144117423397136452242906274565971826708064553079093015977913672628015975569395032806201094717831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5709141704926365447164009753498325109599186859945591332373254081442890777902581267603754968582541468983092348310101845277379845621464253398282227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19096293213706685370709545037762003730785382718768560155347166214804131282182476097422162325031020634591742214575484987886763676098463904606546515871270737231883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanH0) + ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanP6) / (13 : Rat))) = N3.frac (19096293213706685370709545037762003730785382718768560155347166214804131282182476097422162325031020634591742214575484987886763676098463904606546515871270737231883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34124071337 : Int) * 1099511627776 - (136496285347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G027082P05AtanUp - q11EdgeS002G027082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19096293213706685370709545037762003730785382718768560155347166214804131282182476097422162325031020634591742214575484987886763676098463904606546515871270737231883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanH0) + ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P05AtanUp - q11EdgeS002G027082P05AtanDown)) = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082P05AtanSeries.lo = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_529bcc3fb5a4d3ce
  have hBridge52 : q11EdgeS002G027082P05AtanSeries.hi = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95b168f8ca12972d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanH0) - ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanP6) / (13 : Rat))) = q11EdgeS002G027082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanH0) + ((q11EdgeS002G027082P05AtanDown * q11EdgeS002G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P05AtanUp - q11EdgeS002G027082P05AtanDown)) = q11EdgeS002G027082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d3a08783176083a : q11EdgeS002G027082P05AtanShifted.lo = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73593b935654df13 : q11EdgeS002G027082P05AtanShifted.hi = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanShifted_exact : atanS q11EdgeS002G027082P05AtanReduced = q11EdgeS002G027082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P05AtanReduced q11EdgeS002G027082P05AtanRatio q11EdgeS002G027082P05AtanIndex q11EdgeS002G027082P05AtanSeries q11EdgeS002G027082P05AtanShifted
    q11EdgeS002G027082P05AtanIndex_exact q11EdgeS002G027082P05AtanRatio_exact q11EdgeS002G027082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P05AtanSeries.lo = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_529bcc3fb5a4d3ce
  have hBridge5 : q11EdgeS002G027082P05AtanSeries.hi = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95b168f8ca12972d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082P05AtanSeries.lo) = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082P05AtanSeries.hi) = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082P05AtanShifted.lo = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3a08783176083a
  have hBridge17 : q11EdgeS002G027082P05AtanShifted.hi = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73593b935654df13
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082P05AtanSeries.lo) = q11EdgeS002G027082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082P05AtanSeries.hi) = q11EdgeS002G027082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06961055aa1f2d91 : q11EdgeS002G027082P05AtanPositive.lo = N3.frac (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b48d51145f634cb : q11EdgeS002G027082P05AtanPositive.hi = N3.frac (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P05AtanPositive_exact : atanP q11EdgeS002G027082P05AtanMagnitude = q11EdgeS002G027082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P05AtanMagnitude q11EdgeS002G027082P05AtanReduced q11EdgeS002G027082P05AtanShifted q11EdgeS002G027082P05AtanPositive
    q11EdgeS002G027082P05AtanReduced_exact q11EdgeS002G027082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P05AtanMagnitude = N3.frac (3810996825998153067557) (473107238775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt7 : (1 : Int) * 473107238775000000000 < (3810996825998153067557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3337889587223153067556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P05AtanShifted.lo = N3.frac (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3a08783176083a
  have hBridge24 : q11EdgeS002G027082P05AtanShifted.hi = N3.frac (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73593b935654df13
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19096293213847304534158528907824587778001415895011005758683509840294582007428800967397298667389339823004237210416379391999127437426789358671020056682892578209803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P05AtanShifted.hi) = N3.frac (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19096293213667121018694405325213157143193639325759037790407743266870784631398076864331297436846526612659465202195432157912974670310691662276389768595220641398773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P05AtanShifted.lo) = N3.frac (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P05AtanPositive.lo = N3.frac (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06961055aa1f2d91
  have hBridge46 : q11EdgeS002G027082P05AtanPositive.hi = N3.frac (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b48d51145f634cb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P05AtanShifted.hi) = q11EdgeS002G027082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P05AtanShifted.lo) = q11EdgeS002G027082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P05AtanValue_exact : atanI q11EdgeS002G027082P05AtanArgument = q11EdgeS002G027082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P05AtanArgument q11EdgeS002G027082P05AtanMagnitude q11EdgeS002G027082P05AtanPositive q11EdgeS002G027082P05AtanValue
    q11EdgeS002G027082P05AtanMagnitude_exact q11EdgeS002G027082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P05AtanArgument = N3.frac (3810996825998153067557) (473107238775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt7 : (0 : Int) * 473107238775000000000 ≤ (3810996825998153067557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3810996825998153067557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P05AtanPositive.lo = N3.frac (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06961055aa1f2d91
  have hBridge10 : q11EdgeS002G027082P05AtanPositive.hi = N3.frac (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b48d51145f634cb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1591307326970 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 305922516470198701995200243846229833137655536072444445121973046329011893755677612798564455326837636749141812366389958637545876762212472409090802105144981440112748749737951232 rfl
  have hInt13 : (4268041708159916606030937702398324828066462584076000832842900897396775818695735478085707039542469615396894439402749417710187485902256985818194816424934174699634274138079593057 : Int) * 1099511627776 < ((1591307326970 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2643075082183435508699682354025754243094317283207752623723524147188795043425293693695773570849569418428092001364128909334657949659975678192652868400123856959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P05AtanPositive.lo) = N3.frac (1591307326970) 1099511627776 := root129_rdn_cert (1591307326970 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1591307326972 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1135647132255027236523449917554284800801918229469692121677897779228938879969430338365218215641718663861648430043760562854883109899934608601300166230439093945878453218101428223 rfl
  have hInt17 : (4268041708163353333864441151058467515317289913196417881525219028961129482263205229813069352093647245869352778250003890159652923752878606654840623461549356190768412107305155999 : Int) * 1099511627776 ≤ (1591307326972 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1813350466398606974171432680317699275430054589810504947167599414288868057211540968129119810534688391315585383686758305117320716522253542000443504274829744454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G027082P05AtanPositive.hi) = N3.frac (1591307326972) 1099511627776 := root129_rup_cert (1591307326972 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P05AtanValue.lo = N3.frac (795653663485) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G027082P05AtanValue.hi = N3.frac (397826831743) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591307326970 : Int) * 549755813888 = (795653663485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P05AtanPositive.lo) = q11EdgeS002G027082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591307326972 : Int) * 274877906944 = (397826831743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P05AtanPositive.hi) = q11EdgeS002G027082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P05 : EV := ⟨⟨((-662376127785 : Rat) / 1099511627776), ((-662376127783 : Rat) / 1099511627776)⟩, ⟨((928957626683 : Rat) / 2199023255552), ((928957626685 : Rat) / 2199023255552)⟩, ⟨((795653663485 : Rat) / 549755813888), ((397826831743 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G027082P05AtU_exact : edge q11EdgeS002G027082P05U q11EdgeS002G027082Y = q11EdgeS002G027082P05 := by
  refine q11Edge082_exact q11EdgeS002G027082P05U q11EdgeS002G027082Y q11EdgeS002G027082P05LogArgument q11EdgeS002G027082P05AtanArgument q11EdgeS002G027082P05LogValue q11EdgeS002G027082P05AtanValue q11EdgeS002G027082P05
    q11EdgeS002G027082P05LogArgument_exact q11EdgeS002G027082P05AtanArgument_exact q11EdgeS002G027082P05LogValue_exact q11EdgeS002G027082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P05U = N3.frac (3810996825998153067557) (2517072936014286902500) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (2517072936014286902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2517072936014286902499 rfl
  have hInt18 : (0 : Int) * 2517072936014286902500 ≤ (3810996825998153067557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3810996825998153067557 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P05LogValue.lo = N3.frac (928957626683) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082P05LogValue.hi = N3.frac (928957626685) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (928957626683 : Int) * (2199023255552 : Int) = (928957626683 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.lo) = N3.frac (928957626683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (928957626685 : Int) * (2199023255552 : Int) = (928957626685 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.hi) = N3.frac (928957626685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P05AtanValue.lo = N3.frac (795653663485) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G027082P05AtanValue.hi = N3.frac (397826831743) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((928957626683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1270065628869 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1270065628869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3810996825998153067557 : Int) * (-1270065628869 : Int) * (5535101922215968171519304007680000 : Int) = (-4840216080429107244379302646503033 : Int) * 2517072936014286902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4840216080429107244379302646503033) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (795653663485 : Int) * (4324298376731225133999456256 : Int) = (1176342211726879355096484375 : Int) * 1006829174405714761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.lo) = N3.frac (1176342211726879355096484375) (4324298376731225133999456256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4840216080429107244379302646503033 : Int) * 4324298376731225133999456256 + (1176342211726879355096484375 : Int) * 5535101922215968171519304007680000) * (5535101922215968171519304007680000 : Int) = (-3334498049418701669855802646503033 : Int) * 5535101922215968171519304007680000 * 4324298376731225133999456256 := rfl
  have hBridge57 : ((q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.lo)) = N3.frac (-3334498049418701669855802646503033) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((928957626685 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1270065628867 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1270065628867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3810996825998153067557 : Int) * (-1270065628867 : Int) * (5535101922215968171519304007680000 : Int) = (-4840216080421485250727306340367919 : Int) * 2517072936014286902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4840216080421485250727306340367919) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162149188365612566999728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (397826831743 : Int) * (2162149188365612566999728128 : Int) = (588171105864178907608828125 : Int) * 1006829174405714761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.hi) = N3.frac (588171105864178907608828125) (2162149188365612566999728128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162149188365612566999728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4840216080421485250727306340367919 : Int) * 2162149188365612566999728128 + (588171105864178907608828125 : Int) * 5535101922215968171519304007680000) * (5535101922215968171519304007680000 : Int) = (-3334498049409187247248706340367919 : Int) * 5535101922215968171519304007680000 * 2162149188365612566999728128 := rfl
  have hBridge77 : ((q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.hi)) = N3.frac (-3334498049409187247248706340367919) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5535101922215968171519304007680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-662376127785 : Int) * 5535101922215968171519304007680000 ≤ (-3334498049418701669855802646503033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469700346080389929751773437755392 rfl
  have hInt80 : (-3334498049418701669855802646503033 : Int) * 1099511627776 < ((-662376127785 : Int)+1) * 5535101922215968171519304007680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5065401576135578241767530569924607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.lo))) = N3.frac (-662376127785) 1099511627776 := root129_rdn_cert (-662376127785 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5535101922215968171519304007680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-662376127783 : Int)-1) * 5535101922215968171519304007680000 < (-3334498049409187247248706340367919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5395816711941655005648478961401855 rfl
  have hInt84 : (-3334498049409187247248706340367919 : Int) * 1099511627776 ≤ (-662376127783 : Int) * 5535101922215968171519304007680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139285210274313165870825046278144 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.hi))) = N3.frac (-662376127783) 1099511627776 := root129_rup_cert (-662376127783 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P05.g.lo = N3.frac (-662376127785) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-662376127785 : Int) * 1099511627776 = (-662376127785 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.lo))) = q11EdgeS002G027082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P05.g.hi = N3.frac (-662376127783) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-662376127783 : Int) * 1099511627776 = (-662376127783 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P05AtanValue.hi))) = q11EdgeS002G027082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P05.l.lo = N3.frac (928957626683) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (928957626683 : Int) * 2199023255552 = (928957626683 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.lo) = q11EdgeS002G027082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P05.l.hi = N3.frac (928957626685) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (928957626685 : Int) * 2199023255552 = (928957626685 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P05LogValue.hi) = q11EdgeS002G027082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P05.a.lo = N3.frac (795653663485) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (795653663485 : Int) * 549755813888 = (795653663485 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G027082P05AtanValue.lo = q11EdgeS002G027082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P05.a.hi = N3.frac (397826831743) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (397826831743 : Int) * 274877906944 = (397826831743 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G027082P05AtanValue.hi = q11EdgeS002G027082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P05_exact : edge (q11EdgeS002G027082X - pinnedEdge 5) q11EdgeS002G027082Y = q11EdgeS002G027082P05 := by
  rw [q11EdgeS002G027082P05U_exact]
  exact q11EdgeS002G027082P05AtU_exact

end Li2Lean.P0.Q11Data
end
